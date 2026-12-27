import JointEntropy.QuartDefs
import JointEntropy.AdaptiveHeight

/-! four.md §3. On one fixed line of base mass Y, all physical heights
are bounded by X. The kernel and the mass in its upper level cost at
most Y until height X and vanish above X. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid.Quart
variable {d m : ℕ} {p : ℝ}

private theorem kernel_gap {a b : ℝ} (hp : 1 < p) (ha : 0 ≤ a) (hab : a ≤ b) :
    b*kernel p (a/b) + a ≤ b := by
  rcases (ha.trans hab).eq_or_lt with h | h
  · simpa only [← h, zero_mul, zero_add] using hab
  have hp' := zero_lt_one.trans hp
  have hq := sub_nonneg.mpr ((div_le_one h).mpr hab)
  have hc := sub_nonneg.mpr ((div_le_one hp').mpr hp.le)
  have hK : kernel p (a/b) ≤ 1-a/b :=
    (mul_le_of_le_one_right (mul_nonneg hc hq) (sub_le_self _ (Real.rpow_nonneg hq p))).trans
      (mul_le_of_le_one_left hq (sub_le_self _ (by positivity)))
  have h₀ := mul_le_mul_of_nonneg_left hK h.le
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at h₀
  exact le_sub_iff_add_le.mp h₀

theorem line_rectangle (hp : 1 < p) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (j : Fin d) (x : Cell d m) {X : ℝ} (hX : 0 ≤ X)
    (hv : ∀ i, v (update x j i) ≤ X) :
    gridT2 p E v j x + Adaptive.depth E v j x ≤ frac (line E j x) * X := by
  let Y := frac (line E j x)
  let B (t : ℝ) := frac (line (onTop E v t) j x)
  have hi := level_bill_integrable hp E v j x
  have hj := Adaptive.depth_integrable E v j x
  have hu : Integrable ((Iio X).indicator (fun _ => Y)) (volume.restrict (Ioi (0:ℝ))) := by
    change IntegrableOn _ (Ioi (0:ℝ))
    rw [integrableOn_indicator_iff measurableSet_Iio.nullMeasurableSet,
      inter_comm, Ioi_inter_Iio]
    exact integrableOn_const measure_Ioo_lt_top.ne
  rw [gridT2, Adaptive.depth, ← integral_add hi.integrable hj.integrable]
  refine (integral_mono (hi.integrable.add hj.integrable) hu ?_).trans_eq ?_
  · intro t
    change Y*kernel p (B t/Y)+B t ≤ (Iio X).indicator (fun _ => Y) t
    rcases lt_or_ge t X with ht|ht
    · rw [indicator_of_mem (mem_Iio.mpr ht)]
      have hsub : line (onTop E v t) j x ⊆ line E j x := fun _ h => h.1
      exact kernel_gap hp (frac_mem _).1
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _))
    · have he : line (onTop E v t) j x = ∅ := eq_empty_iff_forall_notMem.mpr fun i h =>
        ((hv i).trans ht).not_gt h.2
      have hzero : B t = 0 := by simp [B, he, frac]
      rw [indicator_of_notMem (show t ∉ Iio X from ht.not_gt), hzero]
      simp [kernel]
  · rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioo_of_le hX, sub_zero, mul_comm]

end JointEntropy.Grid.Quart
