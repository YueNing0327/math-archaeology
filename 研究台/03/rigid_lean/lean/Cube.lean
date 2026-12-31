/-
SPDX-License-Identifier: Apache-2.0
All one-coordinate deletions, plus the unsorted multiset of all cell
masses. No model independence or positive support is required.
-/
import Eighth

open Finset Function
noncomputable section
namespace ProjectionEighth

variable {J : Type*} [Fintype J]

/-- One binary response, with the key given by the row. -/
abbrev Table (J : Type*) := J → Bool → ℝ

def cells (A : Table J) : Multiset ℝ :=
  ∑ i, (({A i false} : Multiset ℝ) + {A i true})

def hits (A : Table J) : ℝ := ∑ i, max (A i false) (A i true)
def total (A : Table J) : ℝ := ∑ i, (A i false + A i true)

theorem hist_sum (a : J → ℝ) :
    hist a = ∑ i, ({a i} : Multiset ℝ) := by
  simpa only [sum_eq_multiset_sum, hist, Multiset.map_map, Function.comp_def]
    using (Multiset.sum_map_singleton (hist a)).symm

/-- Rows may be independently reordered in each table. -/
def Aligned (A : Table J) (x y : J → ℝ) : Prop :=
  ∀ i, (A i false = x i ∧ A i true = y i) ∨ (A i false = y i ∧ A i true = x i)

theorem Aligned.observables {A : Table J} {x y : J → ℝ} (h : Aligned A x y) :
    cells A = hist x + hist y ∧ hits A = ∑ i, max (x i) (y i) ∧
    total A = ∑ i, (x i + y i) := by
  unfold cells hits total
  rw [hist_sum, hist_sum, ← sum_add_distrib]
  refine ⟨sum_congr rfl ?_, sum_congr rfl ?_, sum_congr rfl ?_⟩
  all_goals
    intro i _
    rcases h i with ⟨u,v⟩|⟨u,v⟩ <;> simp only [u,v,max_comm,add_comm]

omit [Fintype J] in
/-- Sort each row by the sign of its change, not by its mass. -/
theorem orient {A B : Table J}
    (ha : ∀ i z, 0 ≤ A i z) (hb : ∀ i z, 0 ≤ B i z)
    (hr : ∀ i, A i false + A i true = B i false + B i true)
    {t : ℝ} (hs : ∀ i, |B i false - A i false| = t) :
    ∃ a b : J → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      Aligned A a (fun i => b i+t) ∧ Aligned B (fun i => a i+t) b := by
  let pos (i : J) := A i false ≤ B i false
  let a (i : J) := if pos i then A i false else A i true
  let b (i : J) := if pos i then B i true else B i false
  have xa : ∀ i, 0 ≤ a i := by
    intro i
    unfold a
    split <;> apply ha
  have xb : ∀ i, 0 ≤ b i := by
    intro i
    unfold b
    split <;> apply hb
  have e (i : J) :
      ((A i false = a i ∧ A i true = b i+t) ∨ (A i false = b i+t ∧ A i true = a i)) ∧
      ((B i false = a i+t ∧ B i true = b i) ∨ (B i false = b i ∧ B i true = a i+t)) := by
    by_cases p : pos i
    · have k := hs i
      rw [abs_of_nonneg (sub_nonneg.mpr (show A i false ≤ B i false from p))] at k
      simp only [a,b,ite_eq_left p]
      exact ⟨.inl ⟨trivial,by linarith only [hr i,k]⟩, .inl ⟨by linarith only [k],trivial⟩⟩
    · have k := hs i
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge (show ¬ A i false ≤ B i false from p)))] at k
      simp only [a,b,ite_eq_right p]
      exact ⟨.inr ⟨by linarith only [k],trivial⟩, .inr ⟨trivial,by linarith only [hr i,k]⟩⟩
  have r : Aligned A a (fun i => b i+t) := fun i => (e i).1
  have s : Aligned B (fun i => a i+t) b := fun i => (e i).2
  exact ⟨a,b,xa,xb,r,s⟩

/-- It suffices for paired entries to have a common absolute shift,
possibly in opposite directions in different rows. -/
theorem constant_shift_bound {A B : Table J}
    (ha : ∀ i z, 0 ≤ A i z) (hb : ∀ i z, 0 ≤ B i z)
    (hr : ∀ i, A i false + A i true = B i false + B i true)
    (hc : cells A = cells B)
    {t : ℝ} (ht : 0 ≤ t) (hs : ∀ i, |B i false - A i false| = t) :
    8 * |hits A - hits B| ≤ total A := by
  obtain ⟨a,b,xa,xb,r,s⟩ := orient ha hb hr hs
  obtain ⟨ar,ah,am⟩ := r.observables
  obtain ⟨br,bh,_⟩ := s.observables
  rw [ar,br] at hc
  rw [ah,bh,am]
  simp only [← add_assoc]
  exact histogram_bound xa xb ht hc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A function invariant under single-bit changes is constant on a finite cube. -/
theorem constant_on_cube {f : (ι → Bool) → ℝ}
    (h : ∀ x i, f (update x i false) = f (update x i true)) (x y : ι → Bool) :
    f x = f y := by
  have step (v : ι → Bool) (i : ι) (b : Bool) : f (update v i b) = f v := by
    conv_rhs => rw [← update_eq_self i v]
    cases b <;> cases v i <;> first | rfl | exact h v i | exact (h v i).symm
  have aux (s : Finset ι) : f (s.piecewise x y) = f y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s _ ih => rw [piecewise_insert, step, ih]
  simpa using aux univ

/-- Deleting the response or any one input bit gives the same labelled
marginal counts. This formulation works for any finite number of input bits. -/
def SameFaces (A B : Table (ι → Bool)) : Prop :=
  (∀ x, A x false + A x true = B x false + B x true) ∧
  ∀ x i z, A (update x i false) z + A (update x i true) z =
    B (update x i false) z + B (update x i true) z

theorem SameFaces.shift {A B : Table (ι → Bool)} (hf : SameFaces A B) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ i, |B i false - A i false| = t := by
  let f (x : ι → Bool) := |B x false - A x false|
  have inv (x : ι → Bool) (i : ι) : f (update x i false) = f (update x i true) := by
    have q : B (update x i false) false - A (update x i false) false =
        -(B (update x i true) false - A (update x i true) false) := by
      linarith only [hf.2 x i false]
    unfold f
    rw [q, abs_neg]
  exact ⟨f (fun _ => false),abs_nonneg _,fun i => constant_on_cube inv i _⟩

theorem cube_bound {A B : Table (ι → Bool)}
    (ha : ∀ x z, 0 ≤ A x z) (hb : ∀ x z, 0 ≤ B x z)
    (hf : SameFaces A B) (hc : cells A = cells B) :
    8 * |hits A - hits B| ≤ total A := by
  obtain ⟨t,ht,hs⟩ := hf.shift
  exact constant_shift_bound ha hb hf.1 hc ht hs

end ProjectionEighth
