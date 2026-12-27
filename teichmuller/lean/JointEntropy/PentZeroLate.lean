import JointEntropy.PentZeroGroup2
import JointEntropy.PentZeroGroup3
import JointEntropy.PentZeroGroup4
import JointEntropy.PentZeroGroup5
import JointEntropy.PentZeroGroup6
import JointEntropy.PentZeroGroup7

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

private theorem near_log_band (hL : 0.7 ≤ L) (ht : t ≤ 0.08) (hu : u ∈ Icc t L)
    (hv : v ∈ Icc (0:ℝ) 0.001) (ht₀ : 0 < t) : 0.7*v ≤ u-t+v*logPrice L u := by
  have hu₀ := ht₀.trans_le hu.1
  unfold logPrice
  rcases le_total u 0.1 with h|h
  · have he := log_le_log (by norm_num : (0:ℝ) < 2^2) (show 2^2 ≤ L/u from (le_div_iff₀ hu₀).mpr (by linarith))
    rw [log_pow] at he;push_cast at he
    exact (mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_left
      (by linarith only [he,Real.log_two_gt_d9] : 0.7 ≤ 0.6*log (L/u)) hv.1).trans
        (le_add_of_nonneg_left (sub_nonneg.mpr hu.1)))
  linarith only [h,ht,hv.2,mul_nonneg hv.1 (log_nonneg ((one_le_div hu₀).mpr hu.2))]

theorem root_band (hp : p ∈ Ioc (1:ℝ) 9.411) (hL : L ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t) (hu : u ∈ Icc (tau L*L) L) :
    remainder p t v (2*√(1/L)) 0 ≤ L-tau L*L+u+v*rootPrice L u := by
  have hl := hL.1
  have hu₀ := (mul_pos (tau_mem L).1 hl).trans_le hu.1
  have hr := root_ge_log hL ⟨hu₀,hu.2⟩
  rcases le_total L 0.01 with h₀|h₀
  · have hh := log_nonneg ((one_le_div hu₀).mpr hu.2)
    unfold logPrice at hr
    linarith only [small hp ⟨hl,h₀⟩ ht hv,hu.1,mul_nonneg hv.1 (show 0 ≤ rootPrice L u by linarith)]
  rcases le_or_gt L 0.2 with h₁|h₁
  · have hh := apply_cert band2 hp hl ht hv (by norm_num [val])
      (by unfold insideBox; norm_num [val];constructor <;> constructor <;> linarith only [h₀,h₁,hv.1,hv.2,ht.2]) (by norm_num [val])
    simp only [Goal, ↓reduceIte, Nat.reduceEqDiff, show val 35000000000 = 0.035 by norm_num [val]] at hh
    rw [show tau L = 0.035 by unfold tau; split_ifs <;> linarith] at hu ⊢
    exact hh u hu
  rcases le_or_gt L 0.4 with h₂|h₂
  · have hh := apply_cert band3 hp hl ht hv (by norm_num [val])
      (by unfold insideBox; norm_num [val];constructor <;> constructor <;> linarith only [h₁,h₂,hv.1,hv.2,ht.2]) (by norm_num [val])
    simp only [Goal, ↓reduceIte, Nat.reduceEqDiff, show val 55000000000 = 0.055 by norm_num [val]] at hh
    rw [show tau L = 0.055 by unfold tau; split_ifs <;> linarith] at hu ⊢
    exact hh u hu
  rcases le_or_gt L 0.7 with h₃|h₃
  · have hh := apply_cert band4 hp hl ht hv (by norm_num [val])
      (by unfold insideBox; norm_num [val];constructor <;> constructor <;> linarith only [h₂,h₃,hv.1,hv.2,ht.2]) (by norm_num [val])
    simp only [Goal, ↓reduceIte, Nat.reduceEqDiff, show val 80000000000 = 0.08 by norm_num [val]] at hh
    rw [show tau L = 0.08 by unfold tau; split_ifs <;> linarith] at hu ⊢
    exact hh u hu
  rcases le_total v 0.001 with h₄|h₄
  · have hh := near hp ⟨h₃.le,hL.2⟩ ht hv h₄
    have he := near_log_band h₃.le (mul_le_of_le_one_right (tau_mem L).1.le hL.2 |>.trans (tau_mem L).2)
      hu ⟨hv.1,h₄⟩ (mul_pos (tau_mem L).1 hl)
    linarith only [he,hh,mul_le_mul_of_nonneg_left hr hv.1]
  · have hh := apply_cert band5 hp hl ht hv (by norm_num [val])
      (by unfold insideBox; norm_num [val];constructor <;> constructor <;> linarith only [h₃,hL.2,h₄,hv.1,hv.2,ht.2]) (by norm_num [val])
    simp only [Goal, ↓reduceIte, Nat.reduceEqDiff, show val 80000000000 = 0.08 by norm_num [val]] at hh
    rw [show tau L = 0.08 by unfold tau; split_ifs <;> linarith] at hu ⊢
    exact hh u hu

theorem late (hp : p ∈ Ioc (1:ℝ) 9.411) : ZeroLate p := by
  intro L t v hL ht hv
  have hl := hL.1
  refine ⟨fun _ hu => root_band hp hL ht hv hu,?_,?_⟩
  · intro hL₁ u hu
    rcases le_total v 0.001 with h₄|h₄
    · subst L
      have hh := near hp (by norm_num : (1:ℝ) ∈ Icc (0.7:ℝ) 1) ht hv h₄
      rw [div_one,sqrt_one,mul_one] at hh
      have he := near_log (by norm_num : (0.73:ℝ) ≤ 1) le_rfl hu ⟨hv.1,h₄⟩ (by norm_num)
      linarith only [hh,he]
    · have hh := apply_cert band6 hp hl ht hv (by norm_num [val])
        (by unfold insideBox; norm_num [val];constructor; exact hL₁; constructor <;> linarith only [hL₁,h₄,hv.1,hv.2,ht.2]) (by norm_num [val])
      simp only [Goal, ↓reduceIte, Nat.reduceEqDiff, show val 80000000000 = 0.08 by norm_num [val],show val 1000000000000 = 1 by norm_num [val]] at hh
      simpa [hL₁] using hh u hu
  · intro hL₁ u hu
    rcases le_total v 0.001 with h₄|h₄
    · have hh := near hp ⟨by linarith,hL.2⟩ ht hv h₄
      have he := near_log (by norm_num : (0.73:ℝ) ≤ 0.73) (by norm_num : (0.0292:ℝ) ≤ 0.08) hu ⟨hv.1,h₄⟩ (by norm_num)
      linarith only [hh,he]
    · have hh := apply_cert band7 hp hl ht hv (by norm_num [val])
        (by unfold insideBox; norm_num [val];constructor <;> constructor <;> linarith only [hL₁,h₄,hL.2,hv.1,hv.2,ht.2]) (by norm_num [val])
      simp only [Goal, ↓reduceIte, Nat.reduceEqDiff, show val 29200000000 = 0.0292 by norm_num [val],show val 730000000000 = 0.73 by norm_num [val]] at hh
      exact hh u hu

end JointEntropy.Grid.PentProjection.Zero
