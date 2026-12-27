import JointEntropy.FlowSettlement
import JointEntropy.UnitFaces

/-! Level-space formulation of the remaining row inequalities. Neither
a probability-normalized face law nor a bounded-support competitor is
assumed in the final perimeter assertion. -/
noncomputable section
open MeasureTheory Set JointEntropy
open scoped ENNReal
namespace Teichmuller
variable {n : ℕ} {a : Table n} {p F : ℝ} {B : ℝ → ℝ}

/-- The subgraph over a signed unit face, with its true area times dt. -/
def faceLayers (k : Fin n) (u : Point n → ℝ) : Measure (Point n × ℝ) :=
  ((boxFace (-1) 1 k 1).prod volume).restrict {z | 0 < z.2 ∧ z.2 < u z.1}

theorem faceLayers_mass (k : Fin n) {u : Point n → ℝ}
    (hd : Continuous u) (hu : ∀ x, 0 ≤ u x) :
    faceLayers k u univ = ENNReal.ofReal (∫ x, u x ∂boxFace (-1) 1 k 1) := by
  have hm : MeasurableSet {z : Point n × ℝ | 0 < z.2 ∧ z.2 < u z.1} :=
    (measurableSet_lt (show Measurable (fun _ : Point n × ℝ => (0:ℝ)) from measurable_const)
      measurable_snd).inter (measurableSet_lt measurable_snd (hd.measurable.comp measurable_fst))
  have hi : Integrable u (boxFace (-1) 1 k 1) :=
    boxFace_continuous_integrable hd k (by change (1:ℝ) ∈ Icc (-1) 1; norm_num)
  rw [faceLayers, Measure.restrict_apply_univ, Measure.prod_apply hm,
    ofReal_integral_eq_lintegral_ofReal hi (.of_forall hu)]
  apply lintegral_congr
  intro x
  change volume (Ioo 0 (u x)) = _
  rw [Real.volume_Ioo, sub_zero]

/-- One family of corrected lengths for *all* the rows of this face.
No assumption on the row prices of the original competitor. -/
def LayerRows (a : Table n) (p F : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ u : Point n → ℝ, ContDiff ℝ 1 u → (∀ x, 0 ≤ u x) → ∀ k : Fin n,
    ∃ L : Point n × ℝ → Point n,
      (∀ᵐ z ∂faceLayers k u, L z k = 1 ∧ ∀ i, L z i ∈ Ioc (0:ℝ) 1) ∧
      (∀ i, Integrable (fun z => rowInvoice a p k F B i (L z)) (faceLayers k u)) ∧
      ∀ i, ENNReal.ofReal (∫ z, rowInvoice a p k F B i (L z) ∂faceLayers k u) ≤
        ∫⁻ x, ENNReal.ofReal (faceTerm a p 1 u k 1 i x) ∂boxFace (-1) 1 k 1

theorem unitFaces_of_rows (ha : Positive a) (hp : 1 ≤ p)
    (hs : PriceSafe a p F B) (hr : LayerRows a p F B) :
    UnitFaces a p (∑ i, rowMean a p i) := by
  intro u hd hu k
  obtain ⟨L,hL,hi,hc⟩ := hr u hd hu k
  have hmass := faceLayers_mass k hd.continuous hu
  have : IsFiniteMeasure (faceLayers k u) := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  let C (i : Fin n) := max 0 (∫ z, rowInvoice a p k F B i (L z) ∂faceLayers k u)
  have hh := hs.settle ha hp k L C hL hi (fun _ => le_max_right _ _)
  have hw (i : Fin n) : 0 ≤ rowMean a p i :=
    div_nonneg (integral_nonneg (weight_nonneg ha.nonneg p i)) measureReal_nonneg
  have hu' : Integrable u (boxFace (-1) 1 k 1) :=
    boxFace_continuous_integrable hd.continuous k (by change (1:ℝ) ∈ Icc (-1) 1; norm_num)
  have hC : ∀ i ∈ Finset.univ, 0 ≤ C i := fun _ _ => le_max_left _ _
  have hNN : 0 ≤ ∑ i, rowMean a p i := Finset.sum_nonneg fun i _ => hw i
  have ho := ENNReal.ofReal_le_ofReal hh
  rw [measureReal_def, hmass, ENNReal.toReal_ofReal (integral_nonneg hu), mul_comm,
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hu'.const_mul _)
        (.of_forall fun x => mul_nonneg hNN (hu x)), ENNReal.ofReal_sum_of_nonneg hC] at ho
  refine ho.trans ?_
  rw [lintegral_finsetSum _ (fun i _ => (faceTerm_measurable ha hp hd 1 k 1 i).ennreal_ofReal)]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi₀ : (∫ z, rowInvoice a p k F B i (L z) ∂faceLayers k u) ≤ 0
  · simp [C, max_eq_left hi₀]
  · simpa only [C, max_eq_right (not_le.mp hi₀).le] using hc i

theorem boxWins_of_layers [NeZero n] (hp : 1 ≤ p)
    (h : ∀ a : Table n, Positive a → InBalance a p →
      ∃ F B, PriceSafe a p F B ∧ LayerRows a p F B) :
    BoxWins n p := by
  apply boxWins_of_balanced_unit hp
  intro a ha hb
  obtain ⟨_,_,hs,hr⟩ := h a ha hb
  exact unitFaces_of_rows ha hp hs hr

theorem six_of_layers (hp : 1 ≤ p)
    (h : ∀ a : Table 6, Positive a → InBalance a p → LayerRows a p 2.0472 sixNegative) :
    BoxWins 6 p :=
  boxWins_of_layers hp (fun a ha hb => ⟨_, _, six_safe hb ha hp, h a ha hb⟩)

theorem mid_of_layers (hn : 11 ≤ n) (hp : 1 ≤ p)
    (h : ∀ a : Table n, Positive a → InBalance a p →
      LayerRows a p 1.377 (midB ((n:ℝ)-2))) : BoxWins n p := by
  have : NeZero n := ⟨by omega⟩
  exact boxWins_of_layers hp (fun a ha hb => ⟨_, _, hb.mid_safe ha hp hn, h a ha hb⟩)

end Teichmuller

