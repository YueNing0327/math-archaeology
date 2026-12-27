import JointEntropy.PentCreditConvex

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

def Choice (u β B : ℝ) : Prop :=
  (β = 0 ∧ B = 0.85*u) ∨ (0.79 ≤ u ∧ β = 0 ∧ B = 0.883) ∨
  (u ∈ Icc (0.36:ℝ) 0.61 ∧ β = (1.001-u)/0.641 ∧ B = 0.882*(1-β)) ∨
  (u ∈ Icc (0.61:ℝ) 0.79 ∧ β = (1.001-u)/0.883 ∧ B = u-0.118)
def Rows (γ X τ J z v : ℝ) (strong : Prop) : Prop :=
  Edge γ X τ J 0 (0.85*min z v) ∧
  (strong → Edge γ X τ J 0 (0.883*min z (v/0.79))) ∧
  Strip γ X τ J z v 0.36 0.882 0 (0.882*0.25/0.641*min z (v/0.61)) ∧
  Strip γ X τ J z v 0.118 0.883 (0.492*min z (v/0.61)) (0.672*min z (v/0.79))
variable {h w q j u γ X τ J z v β B : ℝ}
theorem Rows.good {strong : Prop} (s : Rows γ X τ J z v strong) (r : Rate γ X τ)
    (c : Choice u β B) (hq : 0 ≤ q) (hj : 0 ≤ j) (hu : u ≤ 1)
    (hz : q ≤ z) (hv : u*q ≤ v) (hJ : j ≤ J) (hs : 0.79 ≤ u → strong)
    (ha : τ*j ≤ q*B) : Good γ X τ (β*q) j (q*B) := by
  rcases c with ⟨rfl,rfl⟩|⟨hx,rfl,rfl⟩|⟨⟨hx,hy⟩,rfl,rfl⟩|⟨⟨hx,hy⟩,rfl,rfl⟩
  · rw [zero_mul]
    have ht : q*(0.85*u) ≤ 0.85*min z v := by
      have hle := le_min ((mul_le_of_le_one_left hq hu).trans hz) hv
      linarith only [hle]
    exact (s.1.fill r hj hJ (ha.trans ht)).weaken r le_rfl le_rfl ht
  · rw [zero_mul]
    have ht : q*0.883 ≤ 0.883*min z (v/0.79) := by
      have hle := le_min hz (show q ≤ v/0.79 by norm_num [div_eq_mul_inv] at *; linarith only [hv,mul_le_mul_of_nonneg_right hx hq])
      linarith only [hle]
    exact ((s.2.1 (hs hx)).fill r hj hJ (ha.trans ht)).weaken r le_rfl le_rfl ht
  · have h1 := mul_le_mul_of_nonneg_right hx hq
    have h2 := mul_le_mul_of_nonneg_right hy hq
    have h3 := mul_nonneg r.nn hj
    have hl : 0 ≤ q*(0.882*(1-(1.001-u)/0.641)) := h3.trans ha
    have hh : q*(0.882*(1-(1.001-u)/0.641)) ≤ 0.882*0.25/0.641*min z (v/0.61) := by
      rcases le_total z (v/0.61) with h|h
      · rw [min_eq_left h]; norm_num [div_eq_mul_inv] at *; linarith only [hz,h2]
      · rw [min_eq_right h]; norm_num [div_eq_mul_inv] at *; linarith only [hv,h2]
    have he := s.2.2.1.edge r (by norm_num) (by norm_num) (by norm_num) hl hh
    refine (he.fill r hj hJ ha).weaken r (by norm_num [div_eq_mul_inv] at *; linarith only [h2,hq]) (le_min ?_ ?_) le_rfl
    · norm_num [div_eq_mul_inv] at *; linarith only [hz]
    · norm_num [div_eq_mul_inv] at *; linarith only [hv]
  · have h1 := mul_le_mul_of_nonneg_right hx hq
    have h2 := mul_le_mul_of_nonneg_right hy hq
    let m := min z (v/0.61)
    have hm : q ≤ m := le_min hz (by norm_num [div_eq_mul_inv] at *; linarith only [hv,h1])
    have hmz : m ≤ z := min_le_left _ _
    have hmv : m ≤ v/0.61 := min_le_right _ _
    have hh : max (0.492*m) (q*(u-0.118)) ≤ 0.672*min z (v/0.79) := by
      rcases le_total z (v/0.79) with h|h
      · rw [min_eq_left h]; apply max_le <;> norm_num [div_eq_mul_inv] at * <;> linarith only [h2,hz,hmz,hq]
      · rw [min_eq_right h]; apply max_le <;> norm_num [div_eq_mul_inv] at * <;> linarith only [h2,hv,hmv,hq,hm]
    have hle := le_max_right (0.492*m) (q*(u-0.118))
    have he := s.2.2.2.edge r (by norm_num) (by norm_num) (by norm_num) (le_max_left _ _) hh
    refine (he.fill r hj hJ (ha.trans hle)).weaken r (by norm_num [div_eq_mul_inv] at *; linarith only [h2,hq]) ?_ hle
    unfold F
    rcases le_total (0.492*m) (q*(u-0.118)) with h|h
    · rw [max_eq_right h]; apply le_min <;> norm_num [div_eq_mul_inv] at * <;> linarith only [hz,hv]
    · rw [max_eq_left h]; apply le_min <;> norm_num [div_eq_mul_inv] at * <;> linarith only [hmz,hmv,h1,hm]
end JointEntropy.PentCredit
