import JointEntropy.SiteOriginal
import JointEntropy.SiteEdgeCost
import JointEntropy.QuartNormal

/-! Full-scale side ledger retaining the angular coefficient. -/
noncomputable section
open Set Teichmuller
namespace JointEntropy.Grid.Site
open Ramp
variable {d m : ℕ} [NeZero m] {p : ℝ} {c : Pt (d+1)}

theorem rated (hp : 1<p) (hc : 0≤c) (k : Fin (d+1))
    {D : Set (Cell d m)} {f : Fibres d m} (hf : stands D f) :
    gMean p c * ((m:ℝ)^d * widthSum f 1) + 2*qMean p c k * seats D +
      ∑ j, (qMean p c (k.succAbove j) * position D j -
        qHat p c (k.succAbove j) * ((m:ℝ)^d * lossCost p f j 1)) ≤
    seatsPay p c k D f := by
  have h := mul_le_mul_of_nonneg_left (side hp hc (original_projection hp) k hf
    (show (1:ℝ) ∈ Ioc 0 1 by norm_num)) (pow_nonneg (Nat.cast_nonneg m) d)
  rw [wall_one, mul_add,mul_add,mul_left_comm _ (gMean p c),one_mul,
    mul_left_comm _ (2*qMean p c k), area_one,sliceBill,Finset.mul_sum] at h
  simp only [mul_sub,mul_left_comm ((m:ℝ)^d) (qMean p c _),
    mul_left_comm ((m:ℝ)^d) (qHat p c _),proj,axes_one] at h
  exact h

omit [NeZero m] in
theorem angular_nonneg (hp : 1<p) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :
    0 ≤ angular p A i j := Finset.sum_nonneg fun _ _ => tax_nonneg hp _ _ _ _

theorem strong_side (hp : 1<p) (hc : 0≤c) (k : Fin (d+1))
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    gMean p c * Quart.V A + 2*qMean p c k * seats (foot A i) +
      ∑ j, (qMean p c (k.succAbove j) * position (foot A i) j -
        qHat p c (k.succAbove j) * angular p A i j) ≤
    seatsPay p c k (foot A i) (slices A i) := by
  have h := rated hp hc k (stands_slices A i)
  rw [width_one_slices,Quart.volume_eq] at h
  simp only [lossCost,axes_one] at h
  exact h

theorem empty_side (hp : 1<p) (hc : 0≤c) (k : Fin (d+1)) (E : Set (Cell d m)) :
    2*qMean p c k * seats E + ∑ j, qMean p c (k.succAbove j) * position E j ≤
      seatsPay p c k E (blank d m) := by
  have h := rated hp hc k (D := E) (f := blank d m) (fun _ _ => rfl)
  simpa only [blank_width, blank_cost,mul_zero,zero_add,sub_zero] using h

theorem weak_side (hp : 1<p) (hc : 0≤c) (k : Fin (d+1))
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    gMean p c * Quart.V A + 2*qMean p c k * seats (foot A i) +
      ∑ j, qMean p c (k.succAbove j) * Aprice p A i j ≤
    seatsPay p c k (foot A i) (slices A i) +
      seatsPay p c k (badBase (tracks A i)) (blank d m) := by
  have h := add_le_add (strong_side hp hc k A i) (empty_side hp hc k (badBase (tracks A i)))
  refine le_trans ?_ h
  rw [add_add_add_comm,← Finset.sum_add_distrib]
  refine add_le_add (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num)
    (qMean_pos p hc k)) (seats_nonneg _))) (Finset.sum_le_sum fun j _ => ?_)
  unfold Aprice
  linarith only [mul_le_mul_of_nonneg_right (qHat_bounds hp hc (k.succAbove j)).2
    (angular_nonneg hp A i j)]

end JointEntropy.Grid.Site
