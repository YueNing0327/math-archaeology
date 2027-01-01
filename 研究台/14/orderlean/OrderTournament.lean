/-
SPDX-License-Identifier: Apache-2.0
The three-label tournament bound by conservation of losses, with no
survey of tournament orientations or permutations. Developed with OpenAI Codex.
-/
import OrderProjection
import OrderShape

namespace OrderRigidity
noncomputable section
open Finset
open scoped Classical

variable {Ω L : Type*} [Fintype Ω] [Fintype L]

namespace Table
variable (A : Table Ω L)

include A in
theorem complete_label (a : L) : ∃ b c, Three a b c := by
  have n : (univ.erase a).card = 2 := by rw [card_erase_of_mem (mem_univ _),card_univ,A.size]
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (univ.erase a).card by rw [n]; norm_num)
  have k : ((univ.erase a).erase b).card = 1 := by rw [card_erase_of_mem hb,n]
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((univ.erase a).erase b).card by rw [k]; norm_num)
  obtain ⟨cb,ca⟩ := mem_erase.mp hc
  exact ⟨b,c,(mem_erase.mp hb).1.symm,(mem_erase.mp ca).1.symm,cb.symm⟩

include A in
theorem labels : ∃ a b c, Three (a : L) b c := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card L by rw [A.size];norm_num)
  exact ⟨a,A.complete_label a⟩

def loss (i : Ω) (b : L) : ℕ := ∑ a, if A.beats i a b then 1 else 0

theorem loss_triple (i : Ω) {a b c : L} (d : Three a b c) :
    A.loss i b = (if A.beats i a b then 1 else 0) + (if A.beats i c b then 1 else 0) := by
  unfold loss
  rw [d.sum A.size]
  simp [A.irrefl]

theorem loss_bound (i : Ω) (b : L) : A.loss i b ≤ 2 := by
  obtain ⟨a,c,h⟩ := A.complete_label b
  rw [A.loss_triple i h.swap]
  change _ ≤ (1:ℕ)+1
  apply Nat.add_le_add <;> split <;> simp

theorem total_loss (i : Ω) : (∑ b, A.loss i b) = 3 := by
  have unit (a b : L) (e : a ≠ b) :
      (if A.beats i a b then 1 else 0 : ℕ) + (if A.beats i b a then 1 else 0) = 1 := by
    rw [A.flip i a b e]
    by_cases h : A.beats i b a <;> simp [h]
  obtain ⟨a,b,c,d⟩ := A.labels
  rw [d.sum A.size,A.loss_triple i d.swap,A.loss_triple i d,A.loss_triple i d.switch]
  linarith only [unit a b d.ab,unit a c d.ac,unit b c d.bc]

theorem no_loss (i : Ω) (b : L) (h : A.loss i b = 0) (a : L) : ¬A.beats i a b := by
  intro beat
  have l := single_le_sum (s:=univ) (f:=fun x => if A.beats i x b then (1:ℕ) else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ a)
  unfold loss at h
  rw [ite_eq_left beat,h] at l
  exact Nat.not_succ_le_zero _ l

theorem unique_source (i : Ω) : (univ.filter (fun a => A.loss i a=0)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  by_contra ne
  exact A.no_loss i b (mem_filter.mp hb).2 a
    ((A.flip i _ _ ne).mpr (A.no_loss i a (mem_filter.mp ha).2 b))

end Table

namespace Profile
variable (w : Profile)

/-- The affine part cancels on summation. The sole nonlinear correction
is paid once, and only once, for a label with no losses. -/
def rate (k : ℕ) := w.mid + ((k : ℝ)-1)*(w.bot-w.mid) +
    (if k=0 then w.top+w.bot-2*w.mid else 0)

@[simp] theorem first : w.rate 0 = w.top := by simp [rate]; ring
@[simp] theorem second : w.rate 1 = w.mid := by simp [rate]
@[simp] theorem third : w.rate 2 = w.bot := by norm_num [rate]

theorem rate_info (g : Geometric w) {k : ℕ} (hk : k ≤ 2) :
    0 < w.rate k ∧ Real.log (w.rate k) =
      Real.log w.top + k * (Real.log w.mid - Real.log w.top) := by
  by_cases z : k = 0
  · subst k
    exact ⟨by simpa using g.top,by simp⟩
  by_cases o : k = 1
  · subst k
    exact ⟨by simpa using g.mid,by simp⟩
  have e : k = 2 := by omega
  subst k
  refine ⟨by simpa using g.bot,?_⟩
  rw [third]
  push_cast
  linarith only [g.log_relation]

end Profile

namespace Table
variable (A : Table Ω L) (w : Profile)

/-- Fractional reference mass. Missing mass is the slack in the bound. -/
def refMass (i : Ω) (a : L) : ℝ := w.rate (A.loss i a)

theorem total_ref (i : Ω) :
    (∑ a, A.refMass w i a) =
      3*w.mid + ((univ.filter (fun a => A.loss i a=0)).card : ℝ)*(w.top+w.bot-2*w.mid) := by
  unfold refMass Profile.rate
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_sub_distrib]
  have loss : ∑ a, (A.loss i a : ℝ) = 3 := by exact_mod_cast A.total_loss i
  rw [loss,← sum_filter]
  simp only [sum_const,card_univ,A.size,nsmul_eq_mul]
  push_cast
  ring

theorem ref_le (g : Geometric w) (i : Ω) : ∑ a, A.refMass w i a ≤ 1 := by
  rw [A.total_ref]
  have n : ((univ.filter (fun a => A.loss i a=0)).card : ℝ) ≤ 1 :=
    by exact_mod_cast A.unique_source i
  linarith only [mul_le_mul_of_nonneg_right n g.bend.le,w.total]

theorem mid_of_match (eq : ∀ i a, A.post i a = A.refMass w i a)
    (i : Ω) {a b c : L} (d : Three a b c) (ab : A.beats i a b) (bc : A.beats i b c) :
    A.post i b = w.mid := by
  rw [eq,refMass,A.loss_triple i d, ite_eq_left ab,ite_eq_right ((A.flip i _ _ d.bc).mp bc)]
  exact w.second

theorem ranked_of_match (g : Geometric w) (eq : ∀ i a, A.post i a = A.refMass w i a) :
    Ranked A w := by
  refine ⟨?_,fun i _ _ _ d => A.mid_of_match w eq i d,?_,?_⟩
  · intro i a b c d ab bc
    by_contra bad
    have ca := (A.flip i _ _ d.ac.symm).mpr bad
    have sum := A.norm i
    rw [d.sum A.size,A.mid_of_match w eq i d.rotate.rotate ca ab,
        A.mid_of_match w eq i d ab bc,A.mid_of_match w eq i d.rotate bc ca] at sum
    linarith only [sum,g.bend,w.total]
  · intro i a b c d ba bc
    rw [eq,refMass,A.loss_triple i d,ite_eq_right ((A.flip i _ _ d.ab.symm).mp ba),
        ite_eq_right ((A.flip i _ _ d.bc).mp bc)]
    exact w.first
  · intro i a b c d ab cb
    rw [eq,refMass,A.loss_triple i d,ite_eq_left ab,ite_eq_left cb]
    exact w.third

end Table
end
end OrderRigidity
