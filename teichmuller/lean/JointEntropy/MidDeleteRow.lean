import JointEntropy.BadRow
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Row budget after deletion (lower-small §§2–3). Only the chord joining
v = 0 to v = l/2 is needed. H_core gives a stronger chord estimate than
the uniform second-derivative bound, including slope M = 0.776. -/
noncomputable section
namespace JointEntropy
open Set

def deleteRow (M h R l v : ℝ) :=
  psi l - h*psi (l-v) -
    ((1-h)*l+h*v)*positivePrice (1+M) (2*Real.log 2*v/l-Real.log l) -
    M*h*(l-v)*(Real.log (1-v/l)+2*Real.log 2*(v/l)) + (R-2*Real.log 2)*v

variable {M h l R q v w : ℝ}

theorem delete_good_row (hm : 0 ≤ M) (ha : 0 < 1-h) (hl : 0 ≤ l) :
    0 ≤ deleteRow M h R l 0 := by
  have he : deleteRow M h R l 0 = (1-h) * cutPsi (1+M) l := by
    simp [deleteRow, cutPsi]
    ring
  rw [he]
  exact mul_nonneg ha.le (cutPsi_nonneg (le_add_of_nonneg_right hm) hl)

/-- The endpoint makes both prices use the same corrected length. -/
theorem delete_half_row (hm : 0 ≤ M) (ha : 0 < 1-h)
    (hq : 0 ≤ q) (hl : 0 < l) (hr : 0 ≤ R)
    (hd : demand (1+M) (1-h) q ≤ R) :
    0 ≤ q + deleteRow M h R l (l/2) := by
  have hF : 1 ≤ 1+M := le_add_of_nonneg_right hm
  have hFpos : 0 < 1+M := zero_lt_one.trans_le hF
  have hnorm : 1-h = 1-(1+M)*(h/(1+M)) := by rw [mul_div_cancel₀ _ hFpos.ne']
  have hbase := bad_row_half (J := 0) (E := 0) hF ha hnorm hq hl
    (show 0 ≤ R + 0 by simpa) (by simpa using hd)
  have he : deleteRow M h R l (l/2) = rowTerm (1+M) (h/(1+M)) R l (l/2) := by
    have hhalf : l/2/l = 1/2 := by field_simp
    have hlog : 2*Real.log 2*(l/2)/l - Real.log l = -Real.log (l/2) := by
      rw [Real.log_div hl.ne' (by norm_num)]
      field_simp
      ring
    rw [deleteRow, rowTerm, mul_div_cancel₀ _ hFpos.ne', hhalf, hlog,
      show 1-(1/2:ℝ) = 1/2 by norm_num, one_div, Real.log_inv, show l-l/2 = l/2 by ring,
      cutPsi]
    ring
  simpa only [he, zero_mul, add_zero, sub_zero] using hbase

/-- Quantitative entropy gap at the halfway cut. -/
private theorem delete_gap (hw : w ∈ Icc (0:ℝ) 1) :
    w*Real.log 2/2 + w*(1-w)*(1-Real.log 2)/2 ≤ H (1-w/2) := by
  have hh : H (1/2) = Real.log 2/2 := by
    unfold H Real.negMulLog
    rw [one_div, Real.log_inv]
    ring
  have hc := H_core hw (by norm_num : (1/2:ℝ) ∈ Icc (0:ℝ) 1)
  rw [hh, show 1-w+w*(1/2) = 1-w/2 by ring] at hc
  linarith only [hc]

/-- The log length difference of the retained part is paid out of the
same convexity gap in psi; we never drop either term separately. -/
private theorem delete_log_chord (hm : 0 ≤ M)
    (hcurve : M*Real.log 2 ≤ (1+M)*(1-Real.log 2)) (hl : 0 < l)
    (hw : w ∈ Icc (0:ℝ) 1) :
    psi (l-w*(l/2)) + M*(l-w*(l/2)) *
      (Real.log (1-w*(l/2)/l) + 2*Real.log 2*(w*(l/2)/l)) ≤
      (1-w)*psi l + w*psi (l/2) := by
  have h₁ := mul_le_mul_of_nonneg_left (delete_gap hw) (show 0 ≤ l*(1+M) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hcurve (mul_nonneg hl.le
    (mul_nonneg hw.1 (sub_nonneg.mpr hw.2)))
  have hu : 0 < 1-w/2 := by linarith only [hw.2]
  rw [show w*(l/2)/l = w/2 by field_simp, show l-w*(l/2) = l*(1-w/2) by ring,
    psi, psi, psi, Real.log_mul hl.ne' hu.ne', Real.log_div hl.ne' (by norm_num)]
  unfold H Real.negMulLog at h₁
  linarith only [h₁, h₂]

private theorem delete_price_chord (hm : 0 ≤ M) (hh : 0 ≤ h) (ha : 0 < 1-h)
    (hl : 0 < l) (hw : w ∈ Icc (0:ℝ) 1) :
    let G := fun z => positivePrice (1+M) (2*Real.log 2*z/l - Real.log l)
    let A := fun z => (1-h)*l+h*z
    A (w*(l/2))*G (w*(l/2)) ≤ (1-w)*(A 0*G 0) + w*(A (l/2)*G (l/2)) := by
  intro G A
  let U := fun z => 2*Real.log 2*z/l - Real.log l
  have hF := le_add_of_nonneg_right hm (a := (1:ℝ))
  have hw' := sub_nonneg.mpr hw.2
  have hc : G (w*(l/2)) ≤ (1-w)*G 0 + w*G (l/2) := by
    have hconv := (positivePrice_convex hF).2 (mem_univ (U 0)) (mem_univ (U (l/2))) hw' hw.1
      (by ring)
    simp only [smul_eq_mul] at hconv
    rw [show (1-w)*U 0+w*U (l/2) = U (w*(l/2)) by unfold U; ring] at hconv
    exact hconv
  have hG : G 0 ≤ G (l/2) := by
    apply positivePrice_mono hF
    simp only [mul_zero, zero_div]
    have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
    exact sub_le_sub (by positivity) le_rfl
  have hA : A 0 ≤ A (l/2) := by
    unfold A
    rw [mul_zero]
    exact add_le_add le_rfl (by positivity)
  have hA' : 0 ≤ A (w*(l/2)) := by
    unfold A
    exact add_nonneg (by positivity) (mul_nonneg hh (mul_nonneg hw.1 (by positivity)))
  have hg := mul_nonneg (mul_nonneg hw' hw.1)
    (mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hG))
  have hprod := mul_le_mul_of_nonneg_left hc hA'
  unfold A at hg hprod ⊢
  linarith only [hprod, hg]

/-- Chord between the unmodified and the half-deleted rows.
This only uses convexity of the price, not its differentiability. -/
theorem deleteRow_chord (hm : 0 ≤ M)
    (hcurve : M*Real.log 2 ≤ (1+M)*(1-Real.log 2))
    (hh : 0 ≤ h) (ha : 0 < 1-h) (hl : 0 < l) (hw : w ∈ Icc (0:ℝ) 1) :
    (1-w)*deleteRow M h R l 0 + w*deleteRow M h R l (l/2) ≤
      deleteRow M h R l (w*(l/2)) := by
  have h₁ := mul_le_mul_of_nonneg_left (delete_log_chord hm hcurve hl hw) hh
  have h₂ := delete_price_chord hm hh ha hl hw
  dsimp only at h₂
  have he : Real.log (1-l/2/l) + 2*Real.log 2*(l/2/l) = 0 := by
    rw [show l/2/l = 1/2 by field_simp, show 1-(1/2:ℝ) = 1/2 by norm_num,
      one_div, Real.log_inv]
    ring
  simp only [deleteRow, he, show l-l/2 = l/2 by ring, zero_div, sub_zero, Real.log_one, mul_zero,
    add_zero]
  simp only [mul_zero, zero_div, add_zero] at h₂
  linarith only [h₁, h₂]

/-- The strengthened sufficient condition also admits the seven-dimensional
slope 0.776, unlike the uniform curvature test. -/
theorem delete_bad_row_sharp (hm : 0 ≤ M)
    (hcurve : M*Real.log 2 ≤ (1+M)*(1-Real.log 2))
    (hh : 0 ≤ h) (ha : 0 < 1-h) (hq : 0 ≤ q) (hl : 0 < l)
    (hv : v ∈ Icc (0:ℝ) (l/2)) (hr : 0 ≤ R) (hd : demand (1+M) (1-h) q ≤ R) :
    0 ≤ q + deleteRow M h R l v := by
  have ht : 0 < l/2 := by positivity
  have hw : v/(l/2) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hv.1 ht.le, (div_le_one ht).mpr hv.2⟩
  have h₀ := add_nonneg hq (delete_good_row (R := R) hm ha hl.le)
  have h₁ := delete_half_row hm ha hq hl hr hd
  have hc := deleteRow_chord (R := R) hm hcurve hh ha hl hw
  rw [div_mul_cancel₀ _ ht.ne'] at hc
  linarith only [hc, mul_nonneg (sub_nonneg.mpr hw.2) h₀, mul_nonneg hw.1 h₁]

theorem delete_bad_row (hm : 0 ≤ M) (hcurve : 4*Real.log 2*M ≤ 1+M)
    (hh : 0 ≤ h) (ha : 0 < 1-h) (hq : 0 ≤ q) (hl : 0 < l)
    (hv : v ∈ Icc (0:ℝ) (l/2)) (hr : 0 ≤ R) (hd : demand (1+M) (1-h) q ≤ R) :
    0 ≤ q + deleteRow M h R l v := by
  refine delete_bad_row_sharp hm ?_ hh ha hq hl hv hr hd
  have hlog : Real.log 2 ≤ 3/4 := by linarith only [Real.log_two_lt_d9]
  linarith only [hcurve, mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ 1+M)]

theorem delete_curve_0776 :
    (0.776:ℝ)*Real.log 2 ≤ (1+0.776)*(1-Real.log 2) := by
  linarith only [Real.log_two_lt_d9]

end JointEntropy
