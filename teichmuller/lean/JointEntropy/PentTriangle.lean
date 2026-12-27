import JointEntropy.MinAxisFinish
import JointEntropy.FiveJump

/-! Packing §2. Compare the original angular accounts before any discount.
The unused coordinates remain inside the grid sums throughout. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentTriangle
open Site Ramp Quart Cross
variable {d m : ℕ} {p : ℝ}

private theorem aux_mem : Cross.P ∈ Ioc (1:ℝ) Cross.P := by norm_num [Cross.P]

theorem angle_mul (hp : p ∈ Ioc (1:ℝ) 9.411) {I : Set ℝ} (hI : MeasurableSet I) :
    1.032 * Cross.angle p I ≤ Cross.angle Cross.P I := by
  have ht : Antitone (tailLen I) := fun _ _ h =>
    measureReal_mono (inter_subset_inter Subset.rfl (Ioo_subset_Ioo_left h))
      (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)
  have hv (w : ℝ) (hw : w ∈ Ioo (0:ℝ) 1) : tailLen I w ∈ Icc (0:ℝ) 1 := by
    refine ⟨measureReal_nonneg, (ht hw.1.le).trans ?_⟩
    exact (measureReal_mono (μ := volume)
      (show I ∩ Ioo (0:ℝ) 1 ⊆ Ioo 0 1 from inter_subset_right)
      measure_Ioo_lt_top.ne).trans_eq (by rw [Real.volume_real_Ioo_of_le zero_le_one, sub_zero])
  have hi {q : ℝ} (hq : q ∈ Ioc (1:ℝ) Cross.P) :
      IntegrableOn (fun w => ω q (tailLen I w)) (Ioo 0 1 \ I) := by
    have hm : Measurable (fun w => ω q (tailLen I w)) := by
      have h := ht.measurable
      unfold ω
      fun_prop
    suffices h : IntegrableOn (fun w => ω q (tailLen I w)) (Ioo 0 1) from h.mono_set sdiff_subset
    refine IntegrableOn.of_bound measure_Ioo_lt_top hm.aestronglyMeasurable Cross.γ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    obtain ⟨hn,hg⟩ := omega_mem hq (hv w hw)
    rw [Real.norm_of_nonneg hn]
    exact hg
  have hpp : p ∈ Ioc (1:ℝ) Cross.P := ⟨hp.1,hp.2.trans (by norm_num [Cross.P])⟩
  unfold Cross.angle
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((hi hpp).const_mul _) (hi aux_mem) (measurableSet_Ioo.diff hI)
    fun w hw => Five.triangle_angle hp (hv w hw.1)

theorem scaled_mul (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    1.032 * scaled p A t ≤ scaled Cross.P A t := by
  unfold scaled
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (angle_mul hp
    ((strip_measurable A).preimage (measurable_id.div_const _))) ht

theorem angular_mul (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Cell (d+1) m))
    (i : Fin (d+1)) (l : Fin d) :
    1.032 * angular p A i l ≤ angular Cross.P A i l := by
  unfold angular Site.tax
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hi {q : ℝ} (hq : 1 < q) (B : Set (Fin m)) : IntegrableOn (scaled q B) (span a 1) :=
    ((scaled_cont hq B).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      (inter_subset_right.trans Ioo_subset_Icc_self)
  rw [← integral_const_mul]
  exact setIntegral_mono_on ((hi hp.1 _).const_mul _) (hi aux_mem.1 _) (span_measurable a 1)
    fun _ hu => scaled_mul hp _ hu.2.1.le

def wall (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (l : Fin d) :=
  position (foot A i) l + position (badBase (tracks A i)) l

theorem cyclic [NeZero d] [NeZero m] (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Cell (d+1) m))
    {i j k : Fin (d+1)} {l r s : Fin d}
    (hl : i.succAbove l = j) (hr : j.succAbove r = k) (hs : k.succAbove s = i) :
    3*V A + 1.032*(angular p A i l + angular p A j r + angular p A k s) ≤
      wall A i l + wall A j r + wall A k s := by
  have h := MinAxis.cyclic aux_mem A hl hr hs
  unfold Aprice at h
  unfold wall
  linarith only [h, angular_mul hp A i l, angular_mul hp A j r, angular_mul hp A k s]

end JointEntropy.Grid.PentTriangle
