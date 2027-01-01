/-
SPDX-License-Identifier: Apache-2.0
A symbolic attaining law. Label symmetry and two event splits determine
the cylinder probabilities; no permutations are listed or tested.
Developed with OpenAI Codex.
-/
import EmpiricalFive
import Mathlib.Data.Fintype.Perm

namespace OrderRigidity
namespace Uniform
open Finset
open scoped Classical
noncomputable section
variable {L : Type*} [Fintype L]

theorem remap_sum (e : L ≃ Fin 3) (g : Fin 3 → ℝ) :
    ∑ a, g (e a) = g 0 + g 1 + g 2 := by
  have positions : Three (0:Fin 3) 1 2 := ⟨by norm_num,by norm_num,by norm_num⟩
  rw [e.sum_comp,positions.sum (Fintype.card_fin _) g]

/-- The denominator stays symbolic. We do not compute the cardinality
by generating permutations. -/
theorem nonempty_mass (size : Fintype.card L = 3) :
    0 < (Fintype.card (L ≃ Fin 3) : ℝ) := by
  let e := Fintype.equivOfCardEq (size.trans (Fintype.card_fin 3).symm)
  exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (L ≃ Fin 3) from ⟨e⟩))

def law (size : Fintype.card L = 3) (w : Profile) (g : Geometric w) :
    Table (L ≃ Fin 3) L where
  size := size
  mass _ := 1 / Fintype.card (L ≃ Fin 3)
  pos _ := one_div_pos.mpr (nonempty_mass size)
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div,div_self (nonempty_mass size).ne']
  post e a := w.rate (e a).val
  nn e a := (w.rate_info g (Nat.le_of_lt_succ (e a).isLt)).1.le
  norm e := by
    rw [remap_sum e (fun j => w.rate j.val)]
    change w.rate 0 + w.rate 1 + w.rate 2 = 1
    rw [w.first,w.second,w.third,w.total]
  beats := pattern
  irrefl := by intro i a; exact lt_irrefl _
  flip := by
    intro i a b ne
    unfold pattern
    exact ⟨fun lt => not_lt_of_ge lt.le,fun n => lt_of_le_of_ne (le_of_not_gt n) (i.injective.ne ne)⟩

variable (size : Fintype.card L = 3) {w : Profile} (g : Geometric w)

theorem losses (e : L ≃ Fin 3) (a : L) :
    (law size w g).loss e a = (e a).val := by
  unfold Table.loss
  rw [sum_boole]
  have bij : ((univ : Finset L).filter (fun b => pattern e b a)).card =
      (Iio (e a)).card := by
    refine card_bij (fun b _ => e b) ?_ ?_ ?_
    · exact fun b hb => mem_Iio.mpr (mem_filter.mp hb).2
    · exact fun _ _ _ _ he => e.injective he
    · intro j hj
      refine ⟨e.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩,e.apply_symm_apply j⟩
      unfold pattern
      rwa [Equiv.apply_symm_apply,← mem_Iio]
  change Nat.cast (R:=ℕ) ((univ : Finset L).filter (fun b => pattern e b a)).card = _
  simpa using bij

theorem cost (e : L ≃ Fin 3) : (law size w g).meanLoss e = w.budget := by
  unfold Table.meanLoss
  simp only [losses]
  change (∑ a, w.rate (e a).val * (e a).val) = w.budget
  rw [remap_sum e (fun j => w.rate j.val * j.val)]
  change w.rate 0 * ((0 : ℕ):ℝ) + w.rate 1 * ((1:ℕ):ℝ) + w.rate 2 * ((2:ℕ):ℝ) = w.budget
  rw [w.first,w.second,w.third,Profile.budget]
  push_cast
  ring

theorem achieved : Achiever (law size w g) w := by
  constructor
  · unfold Table.expected
    simp only [cost]
    rw [← sum_mul,Table.total,one_mul]
  · have e (r : L ≃ Fin 3) : (law size w g).negEntropy r = -w.entropy := by
      change ∑ a, w.rate (r a).val * Real.log (w.rate (r a).val) = -w.entropy
      rw [remap_sum r (fun j => w.rate j.val * Real.log (w.rate j.val))]
      change w.rate 0 * Real.log (w.rate 0) + w.rate 1 * Real.log (w.rate 1) +
        w.rate 2 * Real.log (w.rate 2) = -w.entropy
      rw [w.first,w.second,w.third,Profile.entropy,neg_neg]
    unfold Table.conditionalEntropy
    simp only [e]
    rw [← sum_mul,Table.total,one_mul,neg_neg]

def relabel (σ : Equiv.Perm L) : Equiv.Perm (L ≃ Fin 3) where
  toFun e := σ.trans e
  invFun e := σ.symm.trans e
  left_inv := by intro e; ext a; simp
  right_inv := by intro e; ext a; simp

theorem relabel_r (σ : Equiv.Perm L) (a b : L) :
    (law size w g).r (σ a) (σ b) = (law size w g).r a b := by
  exact Fintype.sum_equiv (relabel σ) _ _ (fun _ => rfl)

theorem relabel_t (σ : Equiv.Perm L) (a b c : L) :
    (law size w g).t (σ a) (σ b) (σ c) = (law size w g).t a b c := by
  exact Fintype.sum_equiv (relabel σ) _ _ (fun _ => rfl)

theorem pair {a b : L} (ne : a ≠ b) : (law size w g).r a b = 1/2 := by
  have sw := relabel_r size g (Equiv.swap a b) a b
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right] at sw
  linarith only [sw,(law size w g).complement ne]

theorem triple {a b c : L} (d : Three a b c) : (law size w g).t a b c = 1/6 := by
  have first := relabel_t size g (Equiv.swap b c) a b c
  rw [Equiv.swap_apply_of_ne_of_ne d.ab d.ac, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at first
  have next := relabel_t size g (Equiv.swap a c) a c b
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne d.ab.symm d.bc] at next
  linarith only [first,next,pair size g d.ab,((achieved size g).ranked g).insertions d]

theorem entries {a b c : L} (d : Three a b c) :
    let A := law size w g
    A.joint (A.edge a b) a = (2-w.budget)/6 ∧
    A.joint (A.edge a b) b = w.budget/6 ∧ A.joint (A.edge a b) c = 1/6 := by
  let A := law size w g
  have h := (achieved size g).ranked g
  have x : A.joint (A.edge a b) a = (2-w.budget)/6 := by
    rw [h.winner d.rotate.rotate,pair size g d.ab,triple size g d.rotate.rotate]
    unfold Profile.budget
    linarith only [w.total]
  have y : A.joint (A.edge a b) b = w.budget/6 := by
    rw [h.loser d,pair size g d.ab,triple size g d]
    unfold Profile.budget
    ring
  refine ⟨x,y,?_⟩
  have total : (∑ u, A.joint (A.edge a b) u) = 1/2 := (A.sum_joint _).trans (pair size g d.ab)
  rw [d.sum size,x,y] at total
  linarith only [total]

theorem third_label {a b : L} (n : Fintype.card L = 3) (ne : a ≠ b) : ∃ c, Three a b c := by
  have k : ((univ.erase a).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),card_erase_of_mem (mem_univ _),
        card_univ,n]
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((univ.erase a).erase b).card by rw [k]; norm_num)
  obtain ⟨cb,ca⟩ := mem_erase.mp hc
  exact ⟨c,ne,(mem_erase.mp ca).1.symm,cb.symm⟩

theorem rational : RationalEdges (law size w g) := by
  intro a b ne x
  obtain ⟨c,d⟩ := third_label size ne
  obtain ⟨f,s,t⟩ := entries size g d
  have six : Q 6 := ⟨6,by norm_num⟩
  have hx : x ∈ ({a,b,c} : Finset L) := (d.exhaust size) ▸ mem_univ x
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · rw [f]; exact (Q.two.sub w.budgetQ).div six
  · rw [s]; exact w.budgetQ.div six
  · rw [t]; exact Q.one.div six

end
end Uniform
end OrderRigidity
