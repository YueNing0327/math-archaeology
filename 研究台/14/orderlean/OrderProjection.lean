/-
SPDX-License-Identifier: Apache-2.0
Push a finite table through three pairwise comparisons. All statements
below are generic in the label type and in the ordered triple a,b,c.
Developed with OpenAI Codex.
-/
import OrderScalars

namespace OrderRigidity
open Finset
open scoped Classical
noncomputable section

variable {Ω L : Type*}

/-- a,b,c are arbitrary distinct labels. -/
structure Three (a b c : L) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Three
variable {a b c : L} (h : Three a b c)
include h
theorem rotate : Three b c a := ⟨h.bc,h.ab.symm,h.ac.symm⟩
theorem switch : Three a c b := ⟨h.ac,h.ab,h.bc.symm⟩
theorem swap : Three b a c := ⟨h.ab.symm,h.bc,h.ac⟩
theorem exhaust [Fintype L] (size : Fintype.card L = 3) :
    (univ : Finset L) = {a,b,c} := by
  symm
  refine eq_of_subset_of_card_le (subset_univ _) ?_
  simp [h.ab,h.ac,h.bc,size]
theorem sum [Fintype L] {R : Type*} [AddCommMonoid R]
    (size : Fintype.card L = 3) (f : L → R) :
    ∑ i, f i = f a + f b + f c := by
  rw [h.exhaust size]
  simp [h.ab,h.ac,h.bc,add_assoc]
end Three

/-- Ω consists only of positive cells. mass is the cell law; post is
the actual conditional law of X, not an auxiliary product construction. -/
structure Table (Ω L : Type*) [Fintype Ω] [Fintype L] where
  size : Fintype.card L = 3
  mass : Ω → ℝ
  pos : ∀ i, 0 < mass i
  total : ∑ i, mass i = 1
  post : Ω → L → ℝ
  nn : ∀ i a, 0 ≤ post i a
  norm : ∀ i, ∑ a, post i a = 1
  beats : Ω → L → L → Prop
  irrefl : ∀ i a, ¬ beats i a a
  flip : ∀ i a b, a ≠ b → (beats i a b ↔ ¬ beats i b a)

variable [Fintype Ω] [Fintype L]

namespace Table
variable (A : Table Ω L)

def prob (p : Ω → Prop) : ℝ := ∑ i, if p i then A.mass i else 0
def joint (p : Ω → Prop) (d : L) : ℝ :=
  ∑ i, if p i then A.mass i * A.post i d else 0
def edge (a b : L) (i : Ω) := A.beats i a b
def order (a b c : L) (i : Ω) := A.beats i a b ∧ A.beats i b c
def r (a b : L) := A.prob (A.edge a b)
def t (a b c : L) := A.prob (A.order a b c)

theorem prob_ext {p q : Ω → Prop} (e : ∀ i, p i ↔ q i) :
    A.prob p = A.prob q := congrArg A.prob (funext fun i => propext (e i))

theorem partition (p q : Ω → Prop) : A.prob p =
    A.prob (fun i => p i ∧ q i) + A.prob (fun i => p i ∧ ¬ q i) := by
  unfold prob
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : q i <;> simp [h]

theorem sum_joint (p : Ω → Prop) : ∑ d, A.joint p d = A.prob p := by
  unfold joint prob
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : p i
  · simp only [h,ite_true,← mul_sum,A.norm,mul_one]
  · simp [h]

theorem conditional_constant {p : Ω → Prop} {d : L} {u : ℝ}
    (h : ∀ i, p i → A.post i d = u) :
    A.joint p d = u * A.prob p := by
  unfold joint prob
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : p i
  · simp [e,h i e,mul_comm]
  · simp [e]

/-- Sum two conditional branches without imposing rationality of the
finer joint law. Event q is contained in p. -/
theorem conditional_switch {p q : Ω → Prop} {d : L} {u v : ℝ}
    (sub : ∀ i, q i → p i)
    (inside : ∀ i, q i → A.post i d = v)
    (outside : ∀ i, p i → ¬ q i → A.post i d = u) :
    A.joint p d = u * A.prob p + (v-u) * A.prob q := by
  unfold joint prob
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases g : q i
  · rw [ite_eq_left (sub i g),ite_eq_left (sub i g),ite_eq_left g,inside i g]
    ring
  · by_cases h : p i
    · simp [g,h,outside i h g,mul_comm]
    · simp [g,h]

theorem complement {a b : L} (ne : a ≠ b) : A.r a b + A.r b a = 1 := by
  unfold r prob
  rw [← sum_add_distrib,← A.total]
  apply sum_congr rfl
  intro i _
  unfold edge
  rw [A.flip i _ _ ne]
  by_cases h : A.beats i b a <;> simp [h]

end Table

/-- The local equality consequences. They are proved from entropy equality
later; transitivity is not imposed on a raw Table. -/
structure Ranked (A : Table Ω L) (w : Profile) : Prop where
  trans : ∀ i a b c, Three a b c → A.beats i a b → A.beats i b c → A.beats i a c
  mid : ∀ i a b c, Three a b c → A.beats i a b → A.beats i b c → A.post i b = w.mid
  top : ∀ i a b c, Three a b c → A.beats i b a → A.beats i b c → A.post i b = w.top
  bot : ∀ i a b c, Three a b c → A.beats i a b → A.beats i c b → A.post i b = w.bot

/-- Rational projected subtable entries, not rational order masses. -/
def RationalEdges (A : Table Ω L) : Prop :=
  ∀ a b, a ≠ b → ∀ d, Q (A.joint (A.edge a b) d)

theorem RationalEdges.rate {A : Table Ω L} (rat : RationalEdges A)
    {a b : L} (ne : a ≠ b) : Q (A.r a b) := by
  unfold Table.r
  rw [← A.sum_joint]
  exact Q.sum (fun d _ => rat _ _ ne d)

namespace Ranked
variable {A : Table Ω L} {w : Profile} {a b c : L}
variable (h : Ranked A w)

include h

/-- Insert c into the observed comparison a>b by two event partitions. -/
theorem insertions (d : Three a b c) :
    A.t a b c + A.t a c b + A.t c a b = A.r a b := by
  let tail := fun i => A.beats i a b ∧ ¬ A.beats i b c
  have sep : A.r a b = A.t a b c + A.prob tail :=
    A.partition (A.edge a b) (A.edge b c)
  have part : A.prob tail = A.t a c b + A.t c a b := by
    rw [A.partition tail (A.edge a c)]
    apply congrArg₂ (· + ·)
    · apply A.prob_ext
      intro i
      exact ⟨fun e => ⟨e.2,(A.flip i _ _ d.bc.symm).mpr e.1.2⟩,
        fun e => ⟨⟨h.trans i _ _ _ d.switch e.1 e.2,
          (A.flip i _ _ d.bc.symm).mp e.2⟩,e.1⟩⟩
    · apply A.prob_ext
      intro i
      exact ⟨fun e => ⟨(A.flip i _ _ d.ac.symm).mpr e.2,e.1.1⟩,
        fun e => ⟨⟨e.2,(A.flip i _ _ d.bc.symm).mp
          (h.trans i _ _ _ d.rotate.rotate e.1 e.2)⟩,(A.flip i _ _ d.ac.symm).mp e.1⟩⟩
  rw [add_assoc,← part,sep]

theorem loser (d : Three a b c) :
    A.joint (A.edge a b) b = w.bot * A.r a b + (w.mid-w.bot)*A.t a b c := by
  apply A.conditional_switch (fun _ e => e.1) (fun i e => h.mid i _ _ _ d e.1 e.2)
  intro i f nf
  exact h.bot i _ _ _ d f ((A.flip i _ _ d.bc.symm).mpr (fun g => nf ⟨f,g⟩))

theorem winner (d : Three a b c) :
    A.joint (A.edge b c) b = w.top * A.r b c + (w.mid-w.top)*A.t a b c := by
  apply A.conditional_switch (fun _ e => e.2) (fun i e => h.mid i _ _ _ d e.1 e.2)
  intro i f nf
  exact h.top i _ _ _ d ((A.flip i _ _ d.ab.symm).mpr (fun g => nf ⟨g,f⟩)) f

theorem left_signal (rat : RationalEdges A) (d : Three a b c) :
    Q ((w.mid-w.bot)*(A.t a b c - A.r a b / 3)) := by
  apply w.lose_signal (rat.rate d.ab)
  rw [← h.loser d]
  exact rat _ _ d.ab _

theorem balanced (rat : RationalEdges A) (d : Three a b c) : A.r a b = 1/2 :=
  w.insertion (rat.rate d.ab) (h.insertions d) (A.complement d.ac)
    (h.left_signal rat d) (h.left_signal rat d.switch) (h.left_signal rat d.rotate.rotate)

theorem uniform (rat : RationalEdges A) (d : Three a b c) : A.t a b c = 1/6 := by
  have lo := h.left_signal rat d
  have hi : Q ((w.mid-w.top)*(A.t a b c - A.r b c/3)) := by
    apply w.win_signal (rat.rate d.bc)
    rw [← h.winner d]
    exact rat _ _ d.bc _
  rw [h.balanced rat d] at lo
  rw [h.balanced rat d.rotate] at hi
  have z := w.pin lo hi
  linarith only [z]

theorem joint_order (rat : RationalEdges A) (d : Three a b c) :
    A.joint (A.order a b c) a = w.top/6 ∧
    A.joint (A.order a b c) b = w.mid/6 ∧
    A.joint (A.order a b c) c = w.bot/6 := by
  have prob : A.prob (A.order a b c) = 1/6 := h.uniform rat d
  have top : ∀ i, A.order a b c i → A.post i a = w.top :=
    fun i e => h.top i _ _ _ d.swap e.1 (h.trans i _ _ _ d e.1 e.2)
  have mid : ∀ i, A.order a b c i → A.post i b = w.mid :=
    fun i e => h.mid i _ _ _ d e.1 e.2
  have bot : ∀ i, A.order a b c i → A.post i c = w.bot :=
    fun i e => h.bot i _ _ _ d.switch (h.trans i _ _ _ d e.1 e.2) e.2
  rw [A.conditional_constant top,A.conditional_constant mid,A.conditional_constant bot,prob]
  exact ⟨by ring,by ring,by ring⟩

end Ranked
end
end OrderRigidity
