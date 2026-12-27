import JointEntropy.MinAxisSectorRefund
import Mathlib.MeasureTheory.Integral.Prod

/-! Each point of the physical cell belongs to the sector of its
strictly smallest coordinate. We integrate all three indicators on one
product measure. Only ties of real coordinates are null; coincident
cell indices are not excluded. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.MinAxis
open Ramp
variable {m : ℕ}

private abbrev Cube := (ℝ × ℝ) × ℝ
private def law (i : Fin m) := (volume : Measure ℝ).restrict (segment i)
private def boxLaw (i j k : Fin m) := ((law i).prod (law j)).prod (law k)
private def turn (z : Cube) : Cube := ((z.2,z.1.1),z.1.2)
private def pick (z : Cube) : ℝ := if z.2 < min z.1.1 z.1.2 then 1 else 0

local instance law_finite (i : Fin m) : IsFiniteMeasure (law i) :=
  ⟨by rw [law, Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

private theorem law_size (i : Fin m) : (law i).real univ = 1/(m:ℝ) := by
  rw [law, measureReal_def, Measure.restrict_apply_univ]
  exact segment_length i

private theorem pick_meas : Measurable pick :=
  measurable_const.ite (measurableSet_lt measurable_snd
    (measurable_fst.fst.min measurable_fst.snd)) measurable_const

private theorem turn_meas : Measurable turn := by unfold turn; fun_prop

private theorem pick_bound (z : Cube) : ‖pick z‖ ≤ 1 := by
  unfold pick
  split <;> norm_num

private theorem box_int (i j k : Fin m) {f : Cube → ℝ}
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    Integrable f (boxLaw i j k) := by
  unfold boxLaw
  exact Integrable.of_bound hf.aestronglyMeasurable 1 (.of_forall hb)

private theorem rotate (i j k : Fin m) {f : Cube → ℝ} (hf : Measurable f)
    (hb : ∀ z, ‖f z‖ ≤ 1) :
    (∫ z, f z ∂boxLaw i j k) = ∫ z, f (turn z) ∂boxLaw j k i := by
  have hi := box_int i j k hf hb
  have hj := box_int j k i (hf.comp turn_meas) (fun z => hb (turn z))
  simp only [Function.comp_def] at hj
  unfold boxLaw at hi hj ⊢
  rw [integral_prod f hi, integral_prod _ hi.integral_prod_left, integral_prod_symm _ hj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have hm : Measurable (fun y : ℝ × ℝ => f ((x,y.1),y.2)) :=
    hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hxy : Integrable (fun y : ℝ × ℝ => f ((x,y.1),y.2)) ((law j).prod (law k)) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun _ => hb _)
  exact (integral_prod _ hxy).symm

private theorem pick_int (i j k : Fin m) :
    (∫ z, pick z ∂boxLaw i j k) = sector i j k := by
  have h := box_int i j k pick_meas pick_bound
  unfold boxLaw at h ⊢
  rw [integral_prod pick h, integral_prod _ h.integral_prod_left, sector]
  refine integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => ?_))
  have he : (fun z => pick ((x,y),z)) = (Iio (min x y)).indicator (1 : ℝ → ℝ) := by
    funext z
    simp [pick,indicator_apply]
  have hs : Iio (min x y) ∩ segment k = span k (min x y) := by
    ext z
    exact ⟨fun h => ⟨h.2,(segment_sub k h.2).1,h.1⟩, fun h => ⟨h.2.2,h.1⟩⟩
  dsimp only
  rw [he, integral_indicator_one measurableSet_Iio, law,
    measureReal_restrict_apply measurableSet_Iio, hs]
  rfl

private theorem no_tie (i : Fin m) (x : ℝ) : ∀ᵐ y ∂law i, y ≠ x :=
  ae_restrict_of_ae (volume.ae_ne x)

private theorem partition (i j k : Fin m) :
    ∀ᵐ z ∂boxLaw i j k, pick z + pick (turn (turn z)) + pick (turn z) = 1 := by
  have hxy : ∀ᵐ p ∂(law i).prod (law j), p.2 ≠ p.1 := by
    rw [Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.2 ≠ p.1)
      (measurableSet_eq_fun measurable_snd measurable_fst).compl]
    exact .of_forall fun x => no_tie j x
  have hm : Measurable (fun z => pick z + pick (turn (turn z)) + pick (turn z)) :=
    (pick_meas.add (pick_meas.comp (turn_meas.comp turn_meas))).add (pick_meas.comp turn_meas)
  rw [boxLaw, Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_const)]
  filter_upwards [hxy] with p hp
  filter_upwards [no_tie k p.1, no_tie k p.2] with z hz hz'
  simp only [pick,turn,lt_min_iff]
  split_ifs <;> norm_num <;> grind

theorem sector_sum [NeZero m] (i j k : Fin m) :
    sector i j k+sector j k i+sector k i j = (1/(m:ℝ))^3 := by
  have h₁ := box_int i j k pick_meas pick_bound
  have h₂ := box_int i j k (pick_meas.comp (turn_meas.comp turn_meas))
    (fun z => pick_bound (turn (turn z)))
  have h₃ := box_int i j k (pick_meas.comp turn_meas) (fun z => pick_bound (turn z))
  have h₂' : (∫ z, pick (turn (turn z)) ∂boxLaw i j k) = sector j k i :=
    (rotate i j k (pick_meas.comp (turn_meas.comp turn_meas))
      (fun z => pick_bound (turn (turn z)))).trans (pick_int j k i)
  have h₃' : (∫ z, pick (turn z) ∂boxLaw i j k) = sector k i j :=
    (rotate k i j pick_meas pick_bound).symm.trans (pick_int k i j)
  simp only [Function.comp_def] at h₂ h₃
  have h₁₂ : Integrable (fun x => pick x + pick (turn (turn x))) (boxLaw i j k) := h₁.add h₂
  rw [← pick_int i j k, ← h₂', ← h₃', ← integral_add h₁ h₂, ← integral_add h₁₂ h₃]
  have hc : (fun z => pick z + pick (turn (turn z)) + pick (turn z)) =ᵐ[boxLaw i j k]
      (fun _ => (1:ℝ)) := partition i j k
  rw [integral_congr_ae hc, integral_const, smul_eq_mul, mul_one, boxLaw,
    ← univ_prod_univ, measureReal_prod_prod, ← univ_prod_univ, measureReal_prod_prod,
    law_size,law_size,law_size]
  ring

end JointEntropy.Grid.MinAxis
end
