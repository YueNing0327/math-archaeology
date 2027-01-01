/-
SPDX-License-Identifier: Apache-2.0
Equality of the full projection, including all patterns (even unrealizable ones).
No array or list of permutations is used. Developed with OpenAI Codex.
-/
import OrderCost
import Mathlib.Order.Interval.Finset.Fin

namespace OrderRigidity
noncomputable section
open Finset
open scoped Classical

variable {Ω Ω' L : Type*} [Fintype Ω] [Fintype Ω'] [Fintype L]

/-- e labels the positions of an arbitrary strict order. -/
def pattern (e : L ≃ Fin 3) (a b : L) : Prop := e a < e b

namespace Table
variable (A : Table Ω L)

def observed (P : L → L → Prop) (i : Ω) : Prop := A.beats i = P
def projected (P : L → L → Prop) (a : L) := A.joint (A.observed P) a
def conditional (P : L → L → Prop) (a : L) :=
  A.projected P a / A.prob (A.observed P)

end Table

namespace Ranked
variable {A : Table Ω L} {w : Profile} (h : Ranked A w)
include h

theorem strict_loss (i : Ω) {a b : L} (ab : A.beats i a b) :
    A.loss i a < A.loss i b := by
  have ne : a ≠ b := fun e => A.irrefl i b (e ▸ ab)
  unfold Table.loss
  rw [sum_boole, sum_boole]
  simp only [Nat.cast_id]
  apply card_lt_card
  constructor
  · intro x hx
    have xa := (mem_filter.mp hx).2
    have na : x ≠ a := fun e => A.irrefl i a (e ▸ xa)
    have nb : x ≠ b := fun e => (A.flip _ _ _ ne).mp ab (e ▸ xa)
    exact mem_filter.mpr ⟨mem_univ _,h.trans i x a b ⟨na,nb,ne⟩ xa ab⟩
  · intro sub
    exact A.irrefl i a (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,ab⟩))).2

theorem loss_iff (i : Ω) (a b : L) :
    A.beats i a b ↔ A.loss i a < A.loss i b := by
  refine ⟨h.strict_loss i,?_⟩
  intro lt
  have ne : a ≠ b := fun eq => (ne_of_lt lt) (congrArg (A.loss i) eq)
  exact (A.flip _ _ _ ne).mpr (fun ba => (not_lt_of_ge lt.le) (h.strict_loss i ba))

/-- Every row has a permutation of ranks. No case split on directions. -/
theorem represented (i : Ω) : ∃ e : L ≃ Fin 3, A.beats i = pattern e := by
  let k (a : L) : Fin 3 := ⟨A.loss i a,Nat.lt_succ_of_le (A.loss_bound i a)⟩
  have inj : Function.Injective k := by
    intro a b eq
    have n : A.loss i a = A.loss i b := congrArg Fin.val eq
    by_contra ne
    have ab : A.beats i a b :=
      (A.flip i a b ne).mpr (fun ba => (ne_of_lt (h.strict_loss i ba)) n.symm)
    exact ne_of_lt (h.strict_loss i ab) n
  have bij := (Fintype.bijective_iff_injective_and_card k).mpr
    ⟨inj,by rw [Fintype.card_fin,A.size]⟩
  refine ⟨Equiv.ofBijective k bij,?_⟩
  funext a b
  exact propext (h.loss_iff i a b)

/-- A pair of adjacent victories determines the entire comparison
pattern. Labels a,b,c name the three positions; they are not constants. -/
theorem ordered_losses (i : Ω) {a b c : L} (_d : Three a b c) (chain : A.order a b c i) :
    A.loss i a = 0 ∧ A.loss i b = 1 ∧ A.loss i c = 2 := by
  have l₁ := h.strict_loss i chain.1
  have l₂ := h.strict_loss i chain.2
  have m := A.loss_bound i c
  omega

theorem identify (e : L ≃ Fin 3) (i : Ω) :
    A.observed (pattern e) i ↔ A.order (e.symm 0) (e.symm 1) (e.symm 2) i := by
  constructor
  · intro eq
    unfold Table.observed at eq
    unfold Table.order
    rw [eq]
    simp only [pattern,Equiv.apply_symm_apply]
    exact ⟨by norm_num,by norm_num⟩
  · intro chain
    have d : Three (e.symm 0) (e.symm 1) (e.symm 2) :=
      ⟨e.symm.injective.ne (by norm_num),e.symm.injective.ne (by norm_num),
        e.symm.injective.ne (by norm_num)⟩
    obtain ⟨first,middle,last⟩ := h.ordered_losses i d chain
    have value (x : L) : A.loss i x = (e x).val := by
      have hx : x ∈ ({e.symm 0, e.symm 1, e.symm 2} : Finset L) :=
        (d.exhaust A.size) ▸ mem_univ x
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rw [first,e.apply_symm_apply]; rfl
      · rw [middle,e.apply_symm_apply]; rfl
      · rw [last,e.apply_symm_apply]; rfl
    unfold Table.observed
    funext a b
    apply propext
    rw [h.loss_iff i a b,value,value]
    rfl

theorem permutation_prob (rat : RationalEdges A) (e : L ≃ Fin 3) :
    A.prob (A.observed (pattern e)) = 1/6 := by
  rw [A.prob_ext (h.identify e)]
  exact h.uniform rat ⟨e.symm.injective.ne (by norm_num),
    e.symm.injective.ne (by norm_num), e.symm.injective.ne (by norm_num)⟩

theorem impossible {P : L → L → Prop} (bad : ¬ ∃ e : L ≃ Fin 3, P = pattern e) (a : L) :
    A.projected P a = 0 := by
  apply sum_eq_zero
  intro i _
  apply ite_eq_right
  intro eq
  obtain ⟨e,he⟩ := h.represented i
  exact bad ⟨e,eq.symm.trans he⟩

end Ranked

namespace Achiever
variable {A : Table Ω L} {w : Profile} (h : Achiever A w)
include h

/-- Even after compression, each answer's conditional mass depends
only on its rank in the observed permutation. -/
theorem per_permutation (g : Geometric w) (rat : RationalEdges A)
    (e : L ≃ Fin 3) (a : L) :
    A.prob (A.observed (pattern e)) = 1/6 ∧
    A.projected (pattern e) a = w.rate (e a).val / 6 ∧
    A.conditional (pattern e) a = w.rate (e a).val := by
  have prob := (h.ranked g).permutation_prob rat e
  have constant (i : Ω) (eq : A.observed (pattern e) i) :
      A.post i a = w.rate (e a).val := by
    rw [h.match_cells g,Table.refMass]
    apply congrArg w.rate
    unfold Table.observed at eq
    unfold Table.loss
    rw [eq, sum_boole]
    have bij : ((univ : Finset L).filter (fun b => pattern e b a)).card =
        (Iio (e a)).card := by
      refine card_bij (fun b _ => e b) ?_ ?_ ?_
      · exact fun b hb => mem_Iio.mpr (mem_filter.mp hb).2
      · exact fun _ _ _ _ h' => e.injective h'
      · intro j hj
        refine ⟨e.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply j⟩
        unfold pattern
        rwa [Equiv.apply_symm_apply,← mem_Iio]
    simpa using bij
  have joint : A.projected (pattern e) a = w.rate (e a).val / 6 := by
    rw [Table.projected,A.conditional_constant constant,prob]
    ring
  exact ⟨prob,joint,by rw [Table.conditional,joint,prob];ring⟩

/-- Equality of the entire joint law, as functions of the reported
comparison pattern and the answer. Field refinements and cell spaces
can be unrelated. -/
theorem unique {B : Table Ω' L} (k : Achiever B w) (g : Geometric w)
    (rat : RationalEdges A) (rat' : RationalEdges B) : A.projected = B.projected := by
  funext P a
  by_cases valid : ∃ e : L ≃ Fin 3, P = pattern e
  · obtain ⟨e,rfl⟩ := valid
    exact (h.per_permutation g rat e a).2.1.trans (k.per_permutation g rat' e a).2.1.symm
  · rw [(h.ranked g).impossible valid a,(k.ranked g).impossible valid a]

end Achiever
end
end OrderRigidity
