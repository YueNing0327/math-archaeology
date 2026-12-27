import JointEntropy.RampDemand
import JointEntropy.RampRebate
import JointEntropy.RampBulk
import JointEntropy.RampScaledTests
import JointEntropy.RampProject
import JointEntropy.RampMerge
import JointEntropy.RampCap

/-! Inductive step at a tangential face: the rebate never has to
be recovered from scratch. The face below is the same clipped grid. -/
open Set
namespace JointEntropy.Grid.Ramp
variable {d m : ℕ} [NeZero m] {c : Pt (d+1)} {p r t : ℝ}

theorem wall_bound (hr : 9 ≤ r) (hp : 1 < p) (hc : 0 ≤ c) (ih : Claim d m p r)
    (k : Fin (d+1)) {f : Cell d m → ℝ} (hf : ∀ x, 0 ≤ f x) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * bulk f t + 2*qMean p c k*(t*totalArea (active f 0) t) +
      sliced p r c k f t ≤ onWall p c k f t := by
  have hθ := tilt_mem hc k
  have hb := merged_nonneg hc k
  have hmono := merge_mono hp hc k
  have hbal := rebate_balance hθ (merge_mean hp hc k) hmono.1 hmono.2
    (merge_rebate hp hc k) (bulk_bound hf ht.1) (prices_cap hr hf ht.1.le)
    (tiling_bound (active f 0) ht.1.le)
  have h₁ := ih (merged c k) hb f hf t ⟨ht.1.le, ht.2⟩
  rw [demand_eq] at h₁
  have h₂ := scaled_pure hp hb (active f 0) ht.1
  have hmix := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left h₂ hθ.1)) (boost_pos p hc k).le
  rw [sliced_eq]
  refine hbal.trans ((le_trans (le_of_eq ?_) hmix).trans (wall_mix hp hc k hf ht.1))
  simp only [mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem total_rate (hr : 9 ≤ r) (hp : 1 < p) (hc : 0 ≤ c) (ih : Claim d m p r)
    (hn : NormalTest p c (midB r)) {f : Cell (d+1) m → ℝ} (hf : ∀ x, 0 ≤ f x)
    (i : Fin m) (ht : t ∈ Ioc (0:ℝ) 1) :
    gMean p c * (totalArea (active f t) t + ∑ k, bulk (onFace f k i) t) +
      drate p r c f i t ≤ normal p c (active f t) t +
        ∑ k, onWall p c k (onFace f k i) t := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
    wall_bound hr hp hc ih k (f := onFace f k i) (fun _ => hf _) ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [drate, Finset.sum_add_distrib]
  linarith only [h, scaled_normal hn hr hp hc (active f t) ht.1]

end JointEntropy.Grid.Ramp
