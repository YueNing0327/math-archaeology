import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Monotone.Basic

namespace Fawzi.B

abbrev Cell (m : ℕ) := {p : Fin m × Fin m // p.1 ≤ p.2}

def Standard (q : ℕ) {m : ℕ} (s : Finset (Cell m)) : Prop :=
  ¬ ∃ f : Fin (q+1) → Cell m, (∀ i, f i ∈ s) ∧
    StrictMono (fun i => (f i).val.1) ∧ StrictMono (fun i => (f i).val.2)

end Fawzi.B
