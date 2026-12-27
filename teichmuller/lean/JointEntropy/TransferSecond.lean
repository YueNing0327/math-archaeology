import JointEntropy.TransferZoom
import JointEntropy.TransferZero

/-! The auxiliary height of the second layer is v/η; the actual payment
uses Av. Only the increment above the zero-height price is shared. -/

namespace JointEntropy.Grid

variable {d m : ℕ} [NeZero m] {p : ℝ} {c : Pt d}

/-- Rescale the graph with Λ = ηA. Neither the base nor its projections
are dilated. The result does not assume strict positivity on E. -/
theorem projected_scale_le (hp : 1 < p) (hc : 0 ≤ c) {η A : ℝ} (hη : 0 < η) (hA : 0 < A)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    (η*A)*projected p (zoom p c (η*A)) E (fun x => v x/η) ≤
      graphPay p c E (fun x => A*v x) := by
  have hΛ := mul_pos hη hA
  have hv' (x : Cell d m) := div_nonneg (hv x) hη.le
  have h := second_projection hp (zoom_nonneg p hc hΛ) E (fun x => v x/η) hv'
  have heq : (fun x => (η*A)*(v x/η)) = fun x => A*v x := by
    funext x
    rw [mul_comm η, mul_assoc, mul_div_cancel₀ _ hη.ne']
  refine (mul_le_mul_of_nonneg_left h hΛ.le).trans_eq ?_
  rw [graphPay_scale hp hc hΛ _ _ hv', heq]

/-- Only the share α uses the auxiliary graph. The remaining 1-α uses
the zero-height projection on the identical base E. -/
theorem second_share_le (hp : 1 < p) (hc : 0 ≤ c)
    {η A α : ℝ} (hη : 0 < η) (hA : 0 < A) (hα : α ∈ Set.Icc (0:ℝ) 1)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    α*(η*A)*projected p (zoom p c (η*A)) E (fun x => v x/η) +
      (1-α)*(∑ k, zeroMarginal p c k * projMass E k) ≤
    α*graphPay p c E (fun x => A*v x) + (1-α)*graphPay p c E (fun _ => 0) := by
  rw [mul_assoc α]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (projected_scale_le hp hc hη hA E v hv) hα.1)
    (mul_le_mul_of_nonneg_left (zero_projection hp hc E) (sub_nonneg.mpr hα.2))

/-- Fixed physical parameters from ten.md and unified_mid.md §2. -/
theorem billTwo_le (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m))
    (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    billTwo p c E v ≤ payTwo p c E v := by
  have h := second_share_le (η := 0.818) (A := 11.48) (α := 0.52)
    hp hc (by norm_num) (by norm_num) (by norm_num) E v hv
  rw [show (1:ℝ)-0.52 = 0.48 by norm_num] at h
  exact h

end JointEntropy.Grid
