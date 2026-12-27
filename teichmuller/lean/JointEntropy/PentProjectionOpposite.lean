import JointEntropy.PentProjectionRates

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Real

theorem opposite_rates (_hp : p ∈ Ioc (1:ℝ) 9.411) (L b : ℝ) (hL : 0 < L) (hb : b ∈ Icc (0:ℝ) L) :
    0 ≤ earlyRate true L b ∧ 0 ≤ lateRate true L b ∧
    (∀ r ∈ Ioc (0:ℝ) L, 0 ≤ liquid p true L r) ∧
    (∀ r ∈ Ioc (0:ℝ) L, splitAt true L ≤ r → min b (L-r)*earlyRate true L b ≤
      r*(liquid p true L r + (if true then 0 else lift 1 r - lift 1 L))) ∧
    (∀ r ∈ Ioc (0:ℝ) L, r ≤ b+splitAt true L → lateRate true L b ≤ liquid p true L r + lift 1 r - lift 1 L) := by
  let T := splitAt true L
  let u := min L (b+T)
  have ht : tau L ∈ Ioc (0:ℝ) 1 := by unfold tau; split_ifs <;> norm_num
  have he : T = tau L * L := by simp [T,splitAt]
  have hT : 0 < T := he.symm ▸ mul_pos ht.1 hL
  have hTL : T ≤ L := he.symm ▸ mul_le_of_le_one_left hL.le ht.2
  have hu : 0 < u := lt_min hL (add_pos_of_nonneg_of_pos hb.1 hT)
  have huL : u ≤ L := min_le_left _ _
  have hlog {r : ℝ} (hr : 0 < r) (hrL : r ≤ L) := log_nonneg ((one_le_div hr).mpr hrL)
  have hlate : lateRate true L b = 0.6*(lift 1 u-lift 1 L+log (L/u)) := by simp [lateRate,u,T]
  have hliq (r : ℝ) : liquid p true L r = 0.6*log (L/r) := by simp [liquid,inside]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [earlyRate,true_or,↓reduceIte]
    exact le_min (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT.le) (hlog hT hTL)) hb.1)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hL).mpr hb.2)))
  · rw [hlate]
    exact mul_nonneg (by norm_num) (add_nonneg (sub_nonneg.mpr (lift_anti hu huL)) (hlog hu huL))
  · intro r hr
    rw [hliq]
    exact mul_nonneg (by norm_num) (hlog hr.1 hr.2)
  · intro r hr htr
    simp only [earlyRate,true_or,↓reduceIte,hliq,add_zero]
    exact early_entropy hL hb hT hr htr
  · intro r hr htr
    have hru : r ≤ u := le_min hr.2 htr
    have h₁ := log_le_log (div_pos hL hu) (div_le_div_of_nonneg_left hL.le hr.1 hru)
    rw [hlate,hliq]
    linarith only [h₁,lift_anti hr.1 hru,lift_anti hu huL]

end JointEntropy.Grid.PentProjection
