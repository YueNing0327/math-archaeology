/-
SPDX-License-Identifier: Apache-2.0
Filtered probes cannot see paths returning through discarded blocks.
-/
import Window
import Conjectures.Liuxiv.FilteredWordTrace

namespace HiddenReturns.Blocks
noncomputable section
open Matrix

variable {R I S : Type} [CommRing R] [Fintype I] [DecidableEq I] {n : ℕ}

def late (P : Matrix I I R) (M : S → Matrix I I R) (w : List S) :=
  P * (w.map M).prod * P

def early (P : Matrix I I R) (M : S → Matrix I I R) (w : List S) :=
  P * (w.map (fun s => P * M s * P)).prod * P

omit [DecidableEq I] in
private theorem cycle (P C X : Matrix I I R) :
    trace (C * (P * X * P)) = trace (P * C * P * X) := by
  rw [← mul_assoc C (P*X), trace_mul_cycle, ← mul_assoc]

theorem prefix_trace (b : I → Fin n) (M : S → Matrix I I R)
    (D : Matrix I I R) (hM : ∀ s, (M s).BlockTriangular b)
    (hD : D.BlockTriangular b) (w : List S) :
    trace (D * (w.map M).prod) =
      ∑ j : Fin n, trace
        (D.submatrix (fun i : {i // b i = j} => i.val) (fun i : {i // b i = j} => i.val) *
          (w.map (fun s => (M s).submatrix
            (fun i : {i // b i = j} => i.val) (fun i : {i // b i = j} => i.val))).prod) := by
  let F : Option S → Matrix I I R := fun t => t.elim D M
  have hF : ∀ t, (F t).BlockTriangular b := by
    intro t
    cases t with
    | none => exact hD
    | some s => exact hM s
  have h := Conjectures.Liuxiv.FilteredWordTrace R I (Option S) n b F hF
    (none :: w.map some)
  simp only [List.map_cons,List.map_map,List.prod_cons] at h
  exact h

/-- Not just the trace: *every* probe triangular in the same filtration is
    blind to the difference, with arbitrary block sizes and an arbitrary mask. -/
theorem blind (b : I → Fin n) (d : Fin n → R) (hd : ∀ j, d j = 0 ∨ d j = 1)
    (M : S → Matrix I I R) (hM : ∀ s, (M s).BlockTriangular b)
    (C : Matrix I I R) (hC : C.BlockTriangular b) (w : List S) :
    trace (C * late (diagonal (d ∘ b)) M w) =
    trace (C * early (diagonal (d ∘ b)) M w) := by
  let P := diagonal (d ∘ b)
  have hp : P.BlockTriangular b := Matrix.blockTriangular_diagonal _
  have hm : ∀ s, (P * M s * P).BlockTriangular b := fun s => (hp.mul (hM s)).mul hp
  have hc : (P * C * P).BlockTriangular b := (hp.mul hC).mul hp
  unfold late early
  rw [cycle,cycle,prefix_trace b M _ hM hc,
      prefix_trace b (fun s => P * M s * P) _ hm hc]
  apply Finset.sum_congr rfl
  intro j _
  rcases hd j with h | h
  · have z : (P * C * P).submatrix (fun i : {i // b i = j} => i.val)
        (fun i : {i // b i = j} => i.val) = 0 := by
      ext x y
      simp [P, x.property, h]
    simp only [z,zero_mul]
  · have eq : (fun s => (P * M s * P).submatrix (fun i : {i // b i = j} => i.val)
        (fun i : {i // b i = j} => i.val)) =
        (fun s => (M s).submatrix (fun i : {i // b i = j} => i.val)
          (fun i : {i // b i = j} => i.val)) := by
      funext s
      ext x y
      simp [P, x.property, y.property, h]
    rw [eq]

theorem probe {i j : I} (X : Matrix I I R) :
    trace (single j i 1 * X) = X i j := by
  simp [trace_single_mul]

/-- Only strict upper visible block entries can carry nonzero error. -/
theorem same_except (b : I → Fin n) (d : Fin n → R) (hd : ∀ j, d j = 0 ∨ d j = 1)
    (M : S → Matrix I I R) (hM : ∀ s, (M s).BlockTriangular b) (w : List S)
    (i j : I) (bad : late (diagonal (d ∘ b)) M w i j ≠ early (diagonal (d ∘ b)) M w i j) :
    b i < b j ∧ d (b i) = 1 ∧ d (b j) = 1 := by
  have lt : b i < b j := by
    by_contra rev
    have hc : (single j i (1:R)).BlockTriangular b := by
      intro u v huv
      apply single_apply_of_ne
      rintro ⟨rfl,rfl⟩
      exact rev huv
    have eq := blind b d hd M hM _ hc w
    rw [probe,probe] at eq
    exact bad eq
  refine ⟨lt, ?_, ?_⟩
  · exact (hd _).resolve_left fun z => bad (by simp [late,early,z])
  · exact (hd _).resolve_left fun z => bad (by simp [late,early,z])

/-- A product compressed letterwise is the same recursion as in the operator window. -/
theorem early_cons {P : Matrix I I R} (hp : P * P = P)
    (M : S → Matrix I I R) (s : S) (w : List S) :
    early P M (s::w) = (P * M s * P) * early P M w := by
  have right (X : Matrix I I R) : X * P * P = X * P := by rw [mul_assoc,hp]
  simp only [early,List.map_cons,List.prod_cons,← mul_assoc,hp,right]

abbrev endo : Matrix I I ℂ ≃ₐ[ℂ] Module.End ℂ (I → ℂ) := Matrix.toLinAlgEquiv'

theorem as_op {P : Matrix I I ℂ} (hp : P * P = P)
    (M : S → Matrix I I ℂ) (w : List S) :
    late P M w = early P M w ↔ Good (endo P) (fun s => endo (M s)) w := by
  have er : endo (early P M w) = steps (endo P) (fun s => endo (M s)) w := by
    induction w with
    | nil => simp only [early, List.map_nil, List.prod_nil, mul_one, hp, steps]
    | cons s w ih => rw [early_cons hp, map_mul, ih, map_mul, map_mul, steps]
  have prod : endo (w.map M).prod = raw (fun s => endo (M s)) w := by
    clear er
    induction w with
    | nil => simp
    | cons s w ih => rw [List.map_cons,List.prod_cons,map_mul,ih,raw_cons]
  rw [← endo.injective.eq_iff, late, map_mul, map_mul, prod, er]
  rfl

theorem mask_proj (b : I → Fin n) (d : Fin n → R) (hd : ∀ j, d j = 0 ∨ d j = 1) :
    diagonal (d ∘ b) * diagonal (d ∘ b) = diagonal (d ∘ b) := by
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  rcases hd (b i) with z | z <;> simp [z]

/-- Exact test. All probes triangular in the original order are uninformative.
    A reverse probe for each pair of retained, strictly ordered blocks suffices. -/
theorem reverse_probes (b : I → Fin n) (d : Fin n → ℂ)
    (hd : ∀ j, d j = 0 ∨ d j = 1)
    (M : S → Matrix I I ℂ) (hM : ∀ s, (M s).BlockTriangular b) :
    let P := diagonal (d ∘ b)
    let h := Module.finrank ℂ (LinearMap.ker (endo P))
    (∀ w : List S, w.length ≤ h+1 → ∀ i j, b i < b j → d (b i) = 1 → d (b j) = 1 →
          trace (single j i 1 * late P M w) = trace (single j i 1 * early P M w))
      ↔ ∀ w, late P M w = early P M w := by
  intro P h
  have hp : P * P = P := mask_proj b d hd
  have hep : endo P * endo P = endo P := by rw [← map_mul,hp]
  constructor
  · intro t w
    apply (as_op hp M w).mpr
    apply (window (endo P) (fun s => endo (M s)) hep).mp _ w
    intro r hr
    apply (as_op hp M r).mp
    ext i j
    by_contra neq
    obtain ⟨lt,hi,hj⟩ := same_except b d hd M hM r i j neq
    have eq := t r hr i j lt hi hj
    rw [probe,probe] at eq
    exact neq eq
  · intro t w _ i j _ _ _
    rw [t]

end
end HiddenReturns.Blocks
