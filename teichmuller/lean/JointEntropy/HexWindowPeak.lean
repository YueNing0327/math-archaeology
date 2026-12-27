import JointEntropy.HexWindowDefs
import JointEntropy.Peak
import JointEntropy.Demand

/-! The logarithmic branch need not have an interior critical point.
When the log credit is steep enough, compare the growth of its affine
denominator directly with the ratio of widths. -/

namespace JointEntropy.Hex
open Set

variable {F a D s L N k g l b r : ℝ}

theorem crest_bound (hF : 1 ≤ F) (ha : 0 < a) (hD : 0 ≤ D) (hg : 0 ≤ g)
    (hk : 0 < k) (hl : 0 ≤ l) (hb : b ∈ Icc l r) (hb0 : 0 < b) (hr : r ≤ 1) :
    logBranch F a D g k b ≤ logBranch F a D g k (crest F a D g k l r) := by
  unfold crest
  split
  next hw =>
    have hr0 := hb0.trans_le hb.2
    have hd {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) : 0 < a + (D*x + (1-x)*g) :=
      add_pos_of_pos_of_nonneg ha
        (add_nonneg (mul_nonneg hD hx.le) (mul_nonneg (sub_nonneg.mpr hx1) hg))
    have hdb := hd hb0 (hb.2.trans hr)
    have hdr := hd hr0 hr
    have hu : 0 < 1+a := by positivity
    have hratio : (a+(D*r+(1-r)*g))/(a+(D*b+(1-b)*g)) ≤ r/b := by
      rw [div_le_div_iff₀ hdb hb0]
      linarith only [mul_nonneg (sub_nonneg.mpr hb.2) (add_nonneg ha.le hg)]
    have hlog := Real.log_le_log (div_pos hdr hdb) hratio
    rw [Real.log_div hdr.ne' hdb.ne', Real.log_div hr0.ne' hb0.ne'] at hlog
    have h₁ := mul_le_mul_of_nonneg_left hlog (mul_pos (zero_lt_one.trans_le hF) hu).le
    have h₂ := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (Real.log_le_log hb0 hb.2))
    unfold logBranch demand
    rw [Real.log_div hu.ne' hdb.ne', Real.log_div hu.ne' hdr.ne']
    linarith only [h₁,h₂]
  next hw => exact logBranch_peak hF ha hD hg hk (lt_of_not_ge hw) hl hb hb0 hr

/-- When no refund is used, the two other pieces of the minimum
are paid by the affine endpoints and by monotonicity respectively. -/
theorem branch_bound (h : Branch F a D s L N k g l r)
    (hF : 1 ≤ F) (ha : 0 < a) (hD : 0 ≤ D) (hg : 0 ≤ g) (hk : 0 < k)
    (hl : 0 ≤ l) (hb : b ∈ Icc l r) (hb0 : 0 < b) (hr : r ≤ 1)
    (hex : g = 0 ∨ credit L N k b = -2*k*Real.log b) :
    demand F a (D*b+(1-b)*g) ≤ s+credit L N k b := by
  have hlog := (crest_bound hF ha hD hg hk hl hb hb0 hr).trans h.1
  unfold logBranch at hlog
  rcases hex with hz | hz
  · subst g
    obtain ⟨h₁,h₂,h₃⟩ := h.2 rfl
    have haff := (affine_branch (K := L/ρ) hF ha hD hl hb).trans (max_le h₁ h₂)
    have hconst := demand_mono_q hF ha (mul_nonneg hD hl) (mul_le_mul_of_nonneg_left hb.1 hD)
    have hρ : 0 ≤ ρ := by
      unfold ρ rate
      exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    simp only [mul_zero, add_zero] at hlog ⊢
    apply sub_le_iff_le_add'.mp
    rw [credit, quota, ← min_div_div_right hρ, mul_div_right_comm]
    exact le_min (by linarith only [hlog])
      (le_min (by linarith only [haff]) (by linarith only [hconst,h₃]))
  · rw [hz]
    linarith only [hlog]

end JointEntropy.Hex

