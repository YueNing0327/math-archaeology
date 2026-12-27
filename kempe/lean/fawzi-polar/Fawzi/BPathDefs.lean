import Fawzi.BCells
import Mathlib.Data.Finset.Sort

namespace Fawzi.B

def layerRows {m : ℕ} (s : Finset (Cell m)) (d : ℕ) : Finset ℕ :=
  (s.filter fun p => p.val.2.val - p.val.1.val = d).image fun p => p.val.1.val

def PathRows (q m : ℕ) (u : ℕ → Finset ℕ) : Prop :=
  (∀ d, u d ⊆ Finset.range (m-d)) ∧
  (∀ d, (u d).card = min q (m-d)) ∧
  ∀ d i, ∀ hi : i < (u (d+1)).card, ∀ hj : i < (u d).card,
    let a := (u d).orderEmbOfFin rfl ⟨i, hj⟩
    let b := (u (d+1)).orderEmbOfFin rfl ⟨i, hi⟩
    b ≤ a ∧ a ≤ b + 1

end Fawzi.B
