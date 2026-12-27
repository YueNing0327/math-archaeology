import JointEntropy.Weights
import JointEntropy.FaceFormula
import JointEntropy.BoxParam

/-! Continuity in p for an arbitrary competitor (including infinite cost)
and joint continuity in the exponent and the half-widths of centered boxes.
No compact support of the competitor is needed. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ} {s : Point n}

/-- A single integrable majorant works simultaneously for all p ≥ 1. -/
theorem weight_uniform_bound (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    weight a p i x ≤ (1 + ∑ j, a i j) * ‖x‖ := by
  have h₀ : 0 ≤ ∑ j, a i j := Finset.sum_nonneg fun j _ => ha i j
  refine (weight_le_norm ha hp i x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rcases le_total (∑ j, a i j) 1 with h | h
  · exact (Real.rpow_le_one h₀ h (div_nonneg zero_le_one (zero_le_one.trans hp))).trans
      (le_add_of_nonneg_right h₀)
  · have h' : 1/p ≤ 1 := by simpa using one_div_le_one_div_of_le zero_lt_one hp
    exact (Real.rpow_le_rpow_of_exponent_le h h').trans
      (by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one)

theorem weight_parametric_continuous {X : Type*} [TopologicalSpace X]
    (a : Table n) (i : Fin n) {r : X → ℝ} {u : X → Point n}
    (hr : Continuous r) (hr₀ : ∀ z, 0 < r z) (hu : Continuous u) :
    Continuous (fun z => weight a (r z) i (u z)) := by
  unfold weight
  refine Continuous.rpow (continuous_finsetSum _ ?_)
    (continuous_const.div hr (fun z => (hr₀ z).ne'))
    (fun z => .inr (one_div_pos.mpr (hr₀ z)))
  intro j _
  exact continuous_const.mul (((continuous_apply j).comp hu).abs.rpow hr
    (fun z => .inr (hr₀ z)))

theorem weight_continuousAt_exponent (a : Table n) (hp : 1 ≤ p) (i : Fin n) (x : Point n) :
    ContinuousAt (fun q => weight a q i x) p := by
  have hr : Continuous (fun q : ℝ => max (1/2:ℝ) q) := continuous_const.max continuous_id'
  have h := weight_parametric_continuous a i hr
    (fun q => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ q))
    (continuous_const (y := x))
  apply h.continuousAt.congr
  filter_upwards [lt_mem_nhds (by linarith : (1/2:ℝ) < p)] with q hq
  rw [max_eq_right hq.le]

theorem perimeter_continuous_exponent {E : Region n} (ha : 0 ≤ a) (hE : E.FiniteMoment) :
    ContinuousOn (fun p => perimeter a p E) (Ici (1:ℝ)) := by
  intro q hq
  unfold ContinuousWithinAt perimeter
  refine tendsto_finsetSum _ fun i _ => ?_
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun x => ENNReal.ofReal ((1 + ∑ j, a i j) * ‖x‖)) ?_ ?_
    ((hE i).const_mul (1 + ∑ j, a i j)).lintegral_lt_top.ne ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (weight_continuous a hr i).measurable.ennreal_ofReal
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact .of_forall fun x => ENNReal.ofReal_le_ofReal (weight_uniform_bound ha hr i x)
  · exact .of_forall fun x => ENNReal.tendsto_ofReal
      ((weight_continuousAt_exponent a hq i x).tendsto.mono_left nhdsWithin_le_nhds)

theorem cost_continuous_exponent_of_finiteMoment {E : Region n}
    (ha : 0 ≤ a) (hE : E.FiniteMoment) :
    ContinuousOn (fun p => cost a p E) (Ici (1:ℝ)) :=
  fun _ hq => ENNReal.Tendsto.div_const
    (perimeter_continuous_exponent ha hE _ hq) (.inr E.positive.ne')

/-- With a strictly positive table, failure of the moment condition gives
infinite cost at every exponent. It is therefore also a continuous case. -/
theorem cost_continuous_exponent (ha : Positive a) (E : Region n) :
    ContinuousOn (fun p => cost a p E) (Ici (1:ℝ)) := by
  by_cases hE : E.FiniteMoment
  · exact cost_continuous_exponent_of_finiteMoment ha.nonneg hE
  · refine (continuousOn_const (c := (∞:ℝ≥0∞))).congr ?_
    exact fun _ hq => not_lt_top_iff.mp (mt (cost_lt_top_iff_finiteMoment ha hq E).mp hE)

/-- Integrate over a fixed reference face. Clamping below 1/2 leaves the
objective unchanged on a neighborhood of each admissible exponent,
including p = 1, and makes the integrand continuous on the whole product. -/
private theorem reference_face_continuousAt (a : Table n) (hp : 1 ≤ p) (i : Fin n) :
    ContinuousAt (fun z : ℝ × Point n =>
      faceAvg (-1) 1 i 1 (fun x => weight a z.1 i (fun j => z.2 j * x j))) (p,s) := by
  let f := fun (z : ℝ × Point n) (x : Point n) =>
    weight a (max (1/2) z.1) i (fun j => z.2 j * x j)
  have hf : Continuous (uncurry f) :=
    weight_parametric_continuous a i
      (continuous_const.max (continuous_fst.comp continuous_fst))
      (fun z => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left _ z.1.1))
      (show Continuous (fun z : (ℝ × Point n) × Point n =>
        fun j => z.1.2 j * z.2 j) by fun_prop)
  have ht : (1:ℝ) ∈ Icc ((-1 : Point n) i) ((1 : Point n) i) := by
    change (1:ℝ) ∈ Icc (-1) 1
    norm_num
  have hi := continuous_parametric_integral_of_continuous (μ := boxFace (-1) 1 i 1)
    hf (isCompact_Icc (a := (-1:Point n)) (b := 1))
  rw [Measure.restrict_eq_self_of_ae_mem (boxFace_ae_mem_Icc i ht)] at hi
  apply (hi.div_const ((boxFace (-1:Point n) 1 i 1).real univ)).continuousAt.congr
  have hq : ∀ᶠ z in 𝓝 (p,s), (1/2:ℝ) < z.1 :=
    continuousAt_fst.tendsto.eventually_const_lt (by change (1/2:ℝ) < p; linarith)
  filter_upwards [hq] with z hz
  simp only [f, max_eq_right hz.le, faceAvg]

theorem boxObjective_continuousAt (a : Table n) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i) :
    ContinuousAt (fun z : ℝ × Point n => boxObjective a z.1 z.2) (p,s) := by
  unfold ContinuousAt boxObjective
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (reference_face_continuousAt (s := s) a hp i).tendsto.div
    ((continuous_apply i).comp continuous_snd).continuousAt.tendsto (hs i).ne'

theorem boxObjective_joint_continuous (a : Table n) :
    ContinuousOn (fun z : ℝ × Point n => boxObjective a z.1 z.2)
      {z | 1 ≤ z.1 ∧ ∀ i, 0 < z.2 i} :=
  fun _ hz => (boxObjective_continuousAt a hz.1 hz.2).continuousWithinAt

theorem boxObjective_tendsto {ι : Type*} {l : Filter ι} {q : ι → ℝ} {r : ι → Point n}
    (a : Table n) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i)
    (hq : Tendsto q l (𝓝 p)) (hr : Tendsto r l (𝓝 s)) :
    Tendsto (fun k => boxObjective a (q k) (r k)) l (𝓝 (boxObjective a p s)) := by
  have h := (boxObjective_continuousAt a hp hs).tendsto.comp (hq.prodMk_nhds hr)
  simpa only [Function.comp_def] using h

end Teichmuller

