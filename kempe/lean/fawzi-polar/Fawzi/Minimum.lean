import Fawzi.Common

/-! Minimum formulation of Theorem 1. No convention for the minimum
of an empty set is needed: a witness is part of the conclusion. -/

namespace Fawzi

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {S : Set (ι → ℝ)} {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}
    {m : ℕ} {test : ℕ → Prop}

def boundaryDegrees (S : Set (ι → ℝ)) : Set ℕ :=
  {d | ∃ P, BoundaryEquation S P ∧ P.totalDegree = d}

theorem HasEquation.least (he : HasEquation S) :
    ∃ P, BoundaryEquation S P ∧ IsLeast (boundaryDegrees S) P.totalDegree := by
  classical
  obtain ⟨Q, hQ⟩ := he
  have h : ∃ d, d ∈ boundaryDegrees S := ⟨Q.totalDegree, Q, hQ, rfl⟩
  obtain ⟨P, hP, hp⟩ := Nat.find_spec h
  exact ⟨P, hP, ⟨P, hP, rfl⟩, fun _ hn => hp.trans_le (Nat.find_min' h hn)⟩

theorem Verified.minimum (h : Verified m S M L test) :
    ∃ d, IsLeast (boundaryDegrees S) d ∧ test d := by
  obtain ⟨P, hP, hmin⟩ := h.2.2.1.least
  exact ⟨P.totalDegree, hmin, h.2.2.2 P hP⟩

end Fawzi
