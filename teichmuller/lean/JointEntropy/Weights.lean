import JointEntropy.Problem
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Weighted diagonal norms and passage from nonnegative to positive tables.
The competitor's first moment suffices for the limit. No regularity or
moment assumption is made on the boxes in the uniform comparison. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Teichmuller

variable {n : ℕ} {a b : Table n} {p : ℝ}

theorem Positive.nonneg (ha : Positive a) : 0 ≤ a :=
  fun i j => (ha i j).le

private theorem rowSum_nonneg (ha : 0 ≤ a) (p : ℝ) (i : Fin n) (x : Point n) :
    0 ≤ ∑ j, a i j * |x j| ^ p :=
  Finset.sum_nonneg fun j _ => mul_nonneg (ha i j) (Real.rpow_nonneg (abs_nonneg _) _)

theorem weight_nonneg (ha : 0 ≤ a) (p : ℝ) (i : Fin n) (x : Point n) :
    0 ≤ weight a p i x :=
  Real.rpow_nonneg (rowSum_nonneg ha p i x) _

theorem weight_continuous (a : Table n) (hp : 1 ≤ p) (i : Fin n) :
    Continuous (weight a p i) := by
  have hp₀ := zero_le_one.trans hp
  unfold weight
  apply Continuous.rpow_const _ (fun _ => Or.inr (div_nonneg zero_le_one hp₀))
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul ((continuous_apply j).abs.rpow_const (fun _ => .inr hp₀))

theorem weight_continuous_table (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    Continuous (fun a : Table n => weight a p i x) := by
  unfold weight
  apply Continuous.rpow_const _ (fun _ => Or.inr (div_nonneg zero_le_one (zero_le_one.trans hp)))
  exact continuous_finsetSum _ fun j _ =>
    by fun_prop

theorem weight_abs_mono (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n)
    {x y : Point n} (h : ∀ j, |x j| ≤ |y j|) : weight a p i x ≤ weight a p i y := by
  have hp₀ := zero_le_one.trans hp
  refine Real.rpow_le_rpow (rowSum_nonneg ha p i x) (Finset.sum_le_sum ?_)
    (div_nonneg zero_le_one hp₀)
  exact fun j _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (h j) hp₀) (ha i j)

theorem weight_table_mono (ha : 0 ≤ a) (hp : 1 ≤ p) (hab : a ≤ b) (i : Fin n)
    (x : Point n) : weight a p i x ≤ weight b p i x := by
  refine Real.rpow_le_rpow (rowSum_nonneg ha p i x) (Finset.sum_le_sum ?_)
    (div_nonneg zero_le_one (zero_le_one.trans hp))
  exact fun j _ => mul_le_mul_of_nonneg_right (hab i j) (Real.rpow_nonneg (abs_nonneg _) _)

theorem weight_smul (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) (t : ℝ) (x : Point n) :
    weight a p i (t • x) = |t| * weight a p i x := by
  have hp₀ := zero_lt_one.trans_le hp
  have heq : ∀ j, a i j * |(t • x) j| ^ p = |t| ^ p * (a i j * |x j| ^ p) := by
    intro j
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    ring
  unfold weight
  simp_rw [heq, ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (rowSum_nonneg ha p i x),
    one_div, Real.rpow_rpow_inv (abs_nonneg _) hp₀.ne']

theorem weight_add_le (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) (x y : Point n) :
    weight a p i (x+y) ≤ weight a p i x + weight a p i y := by
  let d := fun j => (a i j)^(1/p)
  have hp₀ := zero_lt_one.trans_le hp
  have heq (z : Point n) (j : Fin n) : |d j * z j| ^ p = a i j * |z j| ^ p := by
    have hij : 0 ≤ a i j := ha i j
    unfold d
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hij _),
      Real.mul_rpow (Real.rpow_nonneg hij _) (abs_nonneg _), one_div,
      Real.rpow_inv_rpow hij hp₀.ne']
  have h := Real.Lp_add_le Finset.univ (fun j => d j * x j) (fun j => d j * y j) hp
  have hx (j : Fin n) : d j * x j + d j * y j = d j * (x+y) j := (mul_add _ _ _).symm
  simp_rw [hx, heq] at h
  exact h

theorem weight_convex (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) :
    ConvexOn ℝ univ (weight a p i) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs _
  have h := weight_add_le ha hp i (r • x) (s • y)
  rwa [weight_smul ha hp, weight_smul ha hp, abs_of_nonneg hr, abs_of_nonneg hs] at h

/-- Linear growth in the sup norm on the ambient finite product. -/
theorem weight_le_norm (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    weight a p i x ≤ (∑ j, a i j)^(1/p) * ‖x‖ := by
  have hp₀ := zero_lt_one.trans_le hp
  have hsum : 0 ≤ ∑ j, a i j := Finset.sum_nonneg fun j _ => ha i j
  calc
    _ ≤ ((∑ j, a i j) * ‖x‖^p)^(1/p) := by
      refine Real.rpow_le_rpow (rowSum_nonneg ha p i x) ?_ (by positivity)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (by simpa using norm_le_pi_norm x j) hp₀.le) (ha i j)
    _ = _ := by
      rw [Real.mul_rpow hsum (Real.rpow_nonneg (norm_nonneg _) _), one_div,
        Real.rpow_rpow_inv (norm_nonneg _) hp₀.ne']

theorem perimeter_mono (ha : 0 ≤ a) (hp : 1 ≤ p) (hab : a ≤ b) (E : Region n) :
    perimeter a p E ≤ perimeter b p E :=
  Finset.sum_le_sum fun i _ => lintegral_mono fun x =>
    ENNReal.ofReal_le_ofReal (weight_table_mono ha hp hab i x)

theorem cost_mono (ha : 0 ≤ a) (hp : 1 ≤ p) (hab : a ≤ b) (E : Region n) :
    cost a p E ≤ cost b p E :=
  ENNReal.div_le_div_right (perimeter_mono ha hp hab E) _

/-- Finite first moments of the directional total variations. The carrier
need not be a box, bounded, or specified by a smooth defining function. -/
def Region.FiniteMoment (E : Region n) : Prop :=
  ∀ i, Integrable (fun x : Point n => ‖x‖) (E.derivative i).totalVariation

theorem Region.finiteMoment_of_bound {E : Region n} {R : ℝ}
    (h : ∀ i, ∀ᵐ x ∂(E.derivative i).totalVariation, ‖x‖ ≤ R) : E.FiniteMoment := by
  intro i
  exact Integrable.of_bound continuous_norm.aestronglyMeasurable R
    ((h i).mono fun x hx => by simpa using hx)

theorem Region.FiniteMoment.weight_integrable {E : Region n} (hE : E.FiniteMoment)
    (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) :
    Integrable (weight a p i) (E.derivative i).totalVariation :=
  ((hE i).const_mul ((∑ j, a i j)^(1/p))).mono_nonneg
    (weight_continuous a hp i).aestronglyMeasurable
    (.of_forall (weight_nonneg ha p i)) (.of_forall (weight_le_norm ha hp i))

theorem Region.FiniteMoment.perimeter_lt_top {E : Region n} (hE : E.FiniteMoment)
    (ha : 0 ≤ a) (hp : 1 ≤ p) : perimeter a p E < ∞ :=
  ENNReal.sum_lt_top.mpr fun i _ => (hE.weight_integrable ha hp i).lintegral_lt_top

theorem Region.FiniteMoment.cost_lt_top {E : Region n} (hE : E.FiniteMoment)
    (ha : 0 ≤ a) (hp : 1 ≤ p) : cost a p E < ∞ :=
  ENNReal.div_lt_top (hE.perimeter_lt_top ha hp).ne E.positive.ne'

/-- Lift every entry, including zero entries, by the same amount. -/
def liftTable (a : Table n) (ε : ℝ) : Table n := fun i j => a i j + ε

theorem liftTable_positive (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    Positive (liftTable a ε) :=
  fun i j => add_pos_of_nonneg_of_pos (ha i j) hε

theorem le_liftTable (a : Table n) {ε : ℝ} (hε : 0 ≤ ε) : a ≤ liftTable a ε :=
  fun _ _ => le_add_of_nonneg_right hε

theorem weight_lift_tendsto (a : Table n) (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    Tendsto (fun ε => weight (liftTable a ε) p i x) (𝓝[>] (0:ℝ)) (𝓝 (weight a p i x)) := by
  have h : Continuous (liftTable a) := by unfold liftTable; fun_prop
  have h₀ : liftTable a 0 = a := by ext; simp [liftTable]
  simpa only [Function.comp_def, h₀] using
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (((weight_continuous_table hp i x).comp h).tendsto 0))

theorem perimeter_lift_tendsto {E : Region n} (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hE : E.FiniteMoment) :
    Tendsto (fun ε => perimeter (liftTable a ε) p E) (𝓝[>] (0:ℝ)) (𝓝 (perimeter a p E)) := by
  unfold perimeter
  refine tendsto_finsetSum _ fun i _ => ?_
  have ha₁ := (liftTable_positive ha zero_lt_one).nonneg
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun x => ENNReal.ofReal (weight (liftTable a 1) p i x)) ?_ ?_
    (hE.weight_integrable ha₁ hp i).lintegral_lt_top.ne ?_
  · exact .of_forall fun ε =>
      (weight_continuous (liftTable a ε) hp i).measurable.ennreal_ofReal
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with ε hε
    have hle : liftTable a ε ≤ liftTable a 1 := fun i j => add_le_add_right hε.2 (a i j)
    exact .of_forall fun x => ENNReal.ofReal_le_ofReal
      (weight_table_mono (liftTable_positive ha hε.1).nonneg hp hle i x)
  · exact .of_forall fun x => ENNReal.tendsto_ofReal (weight_lift_tendsto a hp i x)

theorem cost_lift_tendsto {E : Region n} (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hE : E.FiniteMoment) :
    Tendsto (fun ε => cost (liftTable a ε) p E) (𝓝[>] (0:ℝ)) (𝓝 (cost a p E)) :=
  ENNReal.Tendsto.div_const (perimeter_lift_tendsto ha hp hE) (.inr E.positive.ne')

/-- The bound on boxes is uniform before perturbation. After perturbation
their costs can only increase; no convergence of minimizers is used. -/
theorem eventually_defeats_boxes {E : Region n} {C : ℝ≥0∞} (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hE : E.FiniteMoment) (hgap : cost a p E < C)
    (hboxes : ∀ B : Region n, IsBox B → C ≤ cost a p B) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Positive (liftTable a ε) ∧
      ∀ B : Region n, IsBox B → cost (liftTable a ε) p E < cost (liftTable a ε) p B := by
  filter_upwards [self_mem_nhdsWithin,
    (cost_lift_tendsto ha hp hE).eventually_lt_const hgap] with ε hε hlt
  exact ⟨liftTable_positive ha hε, fun B hB => hlt.trans_le
    ((hboxes B hB).trans (cost_mono ha hp (le_liftTable a (mem_Ioi.mp hε).le) B))⟩

theorem defeat_of_uniform_gap {E : Region n} {C : ℝ≥0∞} (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hE : E.FiniteMoment) (hgap : cost a p E < C)
    (hboxes : ∀ B : Region n, IsBox B → C ≤ cost a p B) :
    Defeat n p := by
  obtain ⟨ε, hpos, hstrict⟩ := (eventually_defeats_boxes ha hp hE hgap hboxes).exists
  exact ⟨liftTable a ε, hpos, E, hstrict⟩

/-- A single coefficient controls the price from below. -/
theorem weight_coord_le (ha : 0 ≤ a) (hp : 1 ≤ p) (i j : Fin n) (x : Point n) :
    (a i j)^(1/p) * |x j| ≤ weight a p i x := by
  have hp₀ := zero_lt_one.trans_le hp
  have h : ∀ k ∈ Finset.univ, 0 ≤ a i k * |x k| ^ p :=
    fun k _ => mul_nonneg (ha i k) (Real.rpow_nonneg (abs_nonneg _) _)
  have hh := Real.rpow_le_rpow (h j (Finset.mem_univ _))
    (Finset.single_le_sum h (Finset.mem_univ j)) (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (show 0 ≤ a i j from ha i j)
    (Real.rpow_nonneg (abs_nonneg _) _), one_div,
    Real.rpow_rpow_inv (abs_nonneg _) hp₀.ne'] at hh
  simpa only [weight, one_div] using hh

theorem weight_strict_mono (ha : Positive a) (hp : 1 ≤ p) (i : Fin n)
    {x y : Point n} (hle : ∀ j, |x j| ≤ |y j|) (hlt : ∃ j, |x j| < |y j|) :
    weight a p i x < weight a p i y := by
  have hp₀ := zero_lt_one.trans_le hp
  refine Real.rpow_lt_rpow (rowSum_nonneg ha.nonneg p i x) ?_ (by positivity)
  obtain ⟨j, hj⟩ := hlt
  exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (hle k) hp₀.le) (ha i k).le)
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (abs_nonneg _) hj hp₀) (ha i j)⟩

/-- For a strictly positive reference table, even at a different exponent,
finite cost gives exactly the moment condition needed for passage to the limit. -/
theorem cost_lt_top_iff_finiteMoment (ha : Positive a) (hp : 1 ≤ p) (E : Region n) :
    cost a p E < ∞ ↔ E.FiniteMoment := by
  refine ⟨fun h => ?_, fun hE => hE.cost_lt_top ha.nonneg hp⟩
  have hper : perimeter a p E < ∞ := by
    have hmul := ENNReal.mul_lt_top h E.finite
    rwa [cost, ENNReal.div_mul_cancel E.positive.ne' E.finite.ne] at hmul
  intro i
  have hi : Integrable (weight a p i) (E.derivative i).totalVariation :=
    ⟨(weight_continuous a hp i).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall (weight_nonneg ha.nonneg p i))).mpr
        (ENNReal.sum_lt_top.mp hper i (Finset.mem_univ _))⟩
  let C := ∑ j, ((a i j)^(1/p))⁻¹
  have hC (j : Fin n) : 0 ≤ ((a i j)^(1/p))⁻¹ :=
    inv_nonneg.mpr (Real.rpow_nonneg (ha i j).le _)
  refine (hi.const_mul C).mono_nonneg continuous_norm.aestronglyMeasurable
    (.of_forall norm_nonneg) (.of_forall fun x => ?_)
  have hx := weight_nonneg ha.nonneg p i x
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg (fun j _ => hC j)) hx)).mpr
  intro j
  rw [Real.norm_eq_abs]
  exact ((le_inv_mul_iff₀ (Real.rpow_pos_of_pos (ha i j) _)).mpr
    (weight_coord_le ha.nonneg hp i j x)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ j)) hx)

/-- A best box for the degenerate table supplies a uniform comparison
constant. The perturbed table is not required to have that same optimizer. -/
theorem defeat_of_best_box {E B₀ : Region n} (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hE : E.FiniteMoment) (hgap : cost a p E < cost a p B₀)
    (hbest : ∀ B : Region n, IsBox B → cost a p B₀ ≤ cost a p B) :
    Defeat n p :=
  defeat_of_uniform_gap ha hp hE hgap hbest

end Teichmuller

