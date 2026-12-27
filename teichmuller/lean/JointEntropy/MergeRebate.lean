import JointEntropy.MergeMeanBase
import JointEntropy.GridInvoiceSplit

/-! The projection rebate survives a merge. Rather than introducing a path
parameter, compare the two secants of the convex discount directly. -/
open MeasureTheory Set
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ} {c : Pt (d+1)}

/-- Moving both endpoints to the right decreases the loss per unit power. -/
private theorem rebate_secant (hp : 1 < p) {a v z : ℝ}
    (hv : v ∈ Icc 0 a) (hz : 0 < z) :
    (disc p a - disc p (a+z))/z ≤ (1-disc p (v+z))/(v+z) := by
  have ha := hv.1.trans hv.2
  have ha' := add_pos_of_nonneg_of_pos ha hz
  have hv' := add_pos_of_nonneg_of_pos hv.1 hz
  have h₁ := (disc_convex hp).secant_mono (mem_Ici.mpr (le_refl (0:ℝ)))
    (mem_Ici.mpr hv'.le) (mem_Ici.mpr ha'.le) hv'.ne' ha'.ne' (add_le_add_left hv.2 z)
  have h₂ := (disc_convex hp).secant_mono (mem_Ici.mpr ha'.le)
    (mem_Ici.mpr (le_refl (0:ℝ))) (mem_Ici.mpr ha) ha'.ne (lt_add_of_pos_right a hz).ne ha
  have h0 : disc p 0 = 1 := by simp [disc]
  rw [h0, sub_zero, sub_zero, ← neg_sub 1, neg_div, ← neg_sub 1, neg_div] at h₁
  rw [h0, zero_sub, div_neg, show a-(a+z) = -z by ring, div_neg] at h₂
  exact neg_le_neg_iff.mp (h₁.trans h₂)

private theorem rebate_factor (p : ℝ) (hc : 0 ≤ c) (i : Fin (d+1)) :
    (1-tilt c i) * boost p c i = disc p (c i) := by
  have hci : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  rw [disc, gamma, neg_sub, Real.rpow_sub_one hci.ne', tilt, boost]
  field_simp
  ring

/-- Pointwise comparison before averaging in the removed coordinate. -/
theorem merge_share_le (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) (j : Fin d)
    (x : Pt d) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-tilt c i)*(boost p c i * share p (merged c i) x j) ≤
      share p c (i.insertNth t x) (i.succAbove j) := by
  have hci : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  let z := (1+c i) * powerSum p (merged c i) x
  have hz' := powerSum_nonneg p (merged_nonneg hc i) x
  rcases hz'.eq_or_lt with h | h
  · rw [share, ← h, div_zero, zero_mul, mul_zero, mul_zero]
    exact (share_bounds hp hc _ _).1
  have hz : 0 < z := mul_pos hci h
  have hsum : powerSum p c (i.insertNth t x) = c i * |t|^p + z := by
    have he := powerSum_merged p hc i x
    rw [powerSum_insert, abs_one, Real.one_rpow, mul_one] at he
    rw [powerSum_insert]
    unfold z
    linarith only [he]
  have hv : c i * |t|^p ∈ Icc 0 (c i) := by
    rw [abs_of_pos ht.1]
    exact ⟨mul_nonneg (hc i) (Real.rpow_nonneg ht.1.le _),
      mul_le_of_le_one_right (hc i) (Real.rpow_le_one ht.1.le ht.2.le (zero_lt_one.trans hp).le)⟩
  have hl : disc p (c i) * loss p (merged c i) x = disc p (c i) - disc p (c i+z) := by
    rw [loss, mul_sub, mul_one, disc, disc, disc, show 1+(c i+z) =
      (1+c i)*(1+powerSum p (merged c i) x) by unfold z; ring,
      Real.mul_rpow hci.le (add_nonneg zero_le_one hz')]
  have hr : merged c i j * |x j|^p / powerSum p (merged c i) x =
      c (i.succAbove j) * |x j|^p / z := by
    unfold z
    rw [merged]
    field_simp
  have hn := mul_nonneg (hc (i.succAbove j)) (Real.rpow_nonneg (abs_nonneg (x j)) p)
  rw [← mul_assoc, rebate_factor p hc, share, hr, mul_left_comm, hl, share, loss, hsum,
    Fin.insertNth_apply_succAbove]
  convert mul_le_mul_of_nonneg_left (rebate_secant hp hv hz) hn using 1 <;> ring

/-- The sharp normal coefficient on a merged row, after multiplication
by the original diagonal's fraction, is at most its unmerged rebate. -/
theorem merge_rebate (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) (j : Fin d) :
    (1-tilt c i)*(boost p c i*qHat p (merged c i) j) ≤ qHat p c (i.succAbove j) := by
  have hi := share_integrable hp hc (i.succAbove j)
  have hu := (unit_integrable_iff i _).mp hi
  have hj := ((share_integrable hp (merged_nonneg hc i) j).const_mul
    (boost p c i)).const_mul (1-tilt c i)
  rw [qHat, qHat, ← mul_div_assoc, ← mul_div_assoc, unit_split_integrable hi i,
    ← integral_const_mul, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (integral_mono_ae hj hu.integral_prod_right ?_)
    (gamma_pos hp).le
  filter_upwards [hu.prod_left_ae] with x hx
  have he := setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hx
    measurableSet_Ioo (fun t ht => merge_share_le hp hc i j x ht)
  simpa only [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one,
    one_smul] using he

end JointEntropy.Grid
