import JointEntropy.GridDefs

/-! Updating one coordinate with a fresh symbol preserves counting measure.
No positivity hypothesis is needed on the alphabet size. -/
open Function
namespace JointEntropy.Grid

theorem sum_update {d m : ℕ} (k : Fin d) (w : Cell d m → ℝ) :
    (∑ x, ∑ i : Fin m, w (update x k i)) = (m:ℝ)*∑ x, w x := by
  let swap (p : Cell d m × Fin m) := (update p.1 k p.2, p.1 k)
  have invol : Involutive swap := by
    rintro ⟨x,i⟩
    simp [swap]
  let e := invol.toPerm
  calc
    _ = ∑ p : Cell d m × Fin m, w (e p).1 := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ p : Cell d m × Fin m, w p.1 := Equiv.sum_comp e (fun p => w p.1)
    _ = _ := by simp [Fintype.sum_prod_type, Finset.mul_sum]

end JointEntropy.Grid

