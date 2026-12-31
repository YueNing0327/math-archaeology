/- SPDX-License-Identifier: Apache-2.0
   Noncommutative observations: count adjacent switches, glue two blocks.
   Formalization with OpenAI Codex. -/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
open scoped Classical
namespace WordProbe
open Polynomial

variable {V : Type*}

/-- A mixing operation. No laws are imposed away from [0,1]. -/
structure Blending (V : Type*) where
  mix : ℚ → V → V → V
  zero : ∀ u v, mix 0 u v = u
  one : ∀ u v, mix 1 u v = v

variable {B : Blending V} {T : List V → ℚ}

/-- The observable is affine in each position separately. -/
def Affine (B : Blending V) (T : List V → ℚ) : Prop :=
  ∀ (u v : List V) (x y : V) (s : ℚ), s ∈ Set.Icc 0 1 →
    T (u ++ B.mix s x y :: v) = (1-s)*T (u ++ x::v) + s*T (u ++ y::v)

lemma Affine.left (h : Affine B T) (w : List V) :
    Affine B (fun z => T (w ++ z)) := by
  intro u v x y s hs
  simpa only [List.append_assoc] using h (w ++ u) v x y s hs

lemma Affine.right (h : Affine B T) (w : List V) :
    Affine B (fun z => T (z ++ w)) := by
  intro u v x y s hs
  simpa only [List.append_assoc, List.cons_append] using h u (v ++ w) x y s hs

/-- Number of switches from a fixed starting label. -/
def rest (x : V) : List V → ℕ
  | [] => 0
  | y :: l => (if x = y then 0 else 1) + rest y l

/-- Minimum cuts needed by this word, not counting a cost for its first label. -/
def switches : List V → ℕ
  | [] => 0
  | x::l => rest x l

lemma cons_le (x : V) (l : List V) : switches (x::l) ≤ 1 + switches l := by
  cases l with
  | nil => simp [switches,rest]
  | cons y t =>
    simp only [switches, rest]
    split <;> omega

lemma cons_same (x : V) (l : List V) : switches (x::x::l) = switches (x::l) := by
  simp [switches,rest]

lemma rest_map (g : V → V) (x : V) (l : List V) :
    rest (g x) (l.map g) ≤ rest x l := by
  induction l generalizing x with
  | nil => simp [rest]
  | cons y l ih =>
    simp only [List.map_cons,rest]
    apply Nat.add_le_add _ (ih y)
    by_cases h : x = y
    · simp [h]
    · simp [h]; split <;> omega

lemma switches_map (g : V → V) (l : List V) : switches (l.map g) ≤ switches l := by
  cases l with
  | nil => simp
  | cons x l => exact rest_map g x l

lemma rest_join (a z : V) (u v : List V) :
    rest a ((u ++ [z]) ++ z :: v) = rest a (u ++ [z]) + rest z v := by
  induction u generalizing a with
  | nil => simp [rest]
  | cons b l ih => simp only [List.cons_append, rest, ih, add_assoc]

lemma switches_join (z : V) (u v : List V) :
    switches ((u ++ [z]) ++ z :: v) = switches (u ++ [z]) + switches (z :: v) := by
  cases u with
  | nil => simp [switches,rest]
  | cons a u => exact rest_join a z u v

/-- Simultaneous changes in several positions are polynomial along a common segment. -/
lemma along (h : Affine B T) (a b : V → V) (w : List V) :
    ∃ f : ℚ[X], ∀ s ∈ Set.Icc (0:ℚ) 1,
      f.eval s = T (w.map fun x => B.mix s (a x) (b x)) := by
  induction w generalizing T with
  | nil =>
    exact ⟨C (T []), fun s _ => by simp⟩
  | cons x l ih =>
    obtain ⟨f,hf⟩ := ih (h.left [a x])
    obtain ⟨g,hg⟩ := ih (h.left [b x])
    refine ⟨(1-X)*f + X*g, ?_⟩
    intro s hs
    rw [eval_add,eval_mul,eval_mul,eval_sub,eval_one,eval_X,hf s hs,hg s hs,List.map_cons]
    exact (h [] _ (a x) (b x) s hs).symm

/-- Nonzero polynomials can be made simultaneously nonzero with a common rational mixture. -/
lemma together {f g : ℚ[X]} (hf : f.eval 0 ≠ 0) (hg : g.eval 1 ≠ 0) :
    ∃ s ∈ Set.Icc (0:ℚ) 1, f.eval s ≠ 0 ∧ g.eval s ≠ 0 := by
  have hf' : f ≠ 0 := by intro h; simp [h] at hf
  have hg' : g ≠ 0 := by intro h; simp [h] at hg
  by_contra hn
  apply mul_ne_zero hf' hg'
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite (show (0:ℚ) < 1 by decide)).mono ?_)
  intro s hs
  change eval s (f * g) = eval s 0
  rw [eval_mul,eval_zero]
  by_cases z : eval s f = 0
  · simp [z]
  · have e : eval s g = 0 := by
      by_contra zz
      exact hn ⟨s,hs,z,zz⟩
    simp [e]

/-- Two independent factors can share the adjacent regime, at no extra switch cost. -/
theorem glue {F G : List V → ℚ} (hF : Affine B F) (hG : Affine B G)
    {u v : List V} (hu : u ≠ []) (hv : v ≠ []) (fu : F u ≠ 0) (gv : G v ≠ 0) :
    ∃ u' v' : List V, u'.length = u.length ∧ v'.length = v.length ∧
      F u' ≠ 0 ∧ G v' ≠ 0 ∧ switches (u' ++ v') ≤ switches u + switches v := by
  obtain ⟨l,x,rfl⟩ := (List.eq_nil_or_concat' u).resolve_left hu
  obtain ⟨y,r,rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨f,hf⟩ := along hF id (fun _ => y) (l ++ [x])
  obtain ⟨g,hg⟩ := along hG (fun _ => x) id (y :: r)
  have f0 : f.eval 0 ≠ 0 := by
    rw [hf 0 (by simp)]
    simpa [B.zero] using fu
  have g1 : g.eval 1 ≠ 0 := by
    rw [hg 1 (by simp)]
    simpa [B.one] using gv
  obtain ⟨s,hs,nf,ng⟩ := together f0 g1
  let a := fun u => B.mix s u y
  let b := fun v => B.mix s x v
  refine ⟨(l ++ [x]).map a, (y::r).map b, List.length_map _, List.length_map _,
    (hf s hs) ▸ nf, (hg s hs) ▸ ng, ?_⟩
  refine le_trans ?_ (Nat.add_le_add (switches_map a _) (switches_map b _))
  simp only [List.map_append,List.map_cons,List.map_nil]
  exact (switches_join (B.mix s x y) _ _).le

end WordProbe
