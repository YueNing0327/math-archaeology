/-
SPDX-License-Identifier: Apache-2.0
Sharp separation between a fractional table and deterministic reconstruction.
Developed with OpenAI Codex.
-/
import Obstruction
import Conjectures.SampleCompression.MaximumFeasibleTableSupport

namespace DeskSeparation
open PI8AProofPI8Reduction Finset Axis Word

/-- A pair of equally weighted outputs at each key. -/
def pair : Key Axis → Word × Word
  | none => (R,S)
  | some (a,false) => (U,S)
  | some (a,true) => (T,V)
  | some (b,false) => (B,A)
  | some (b,true) => (T,R)
  | some (c,false) => (V,A)
  | some (c,true) => (B,U)
  | some (d,false) => (Q,Q)
  | some (d,true) => (P,P)

theorem send_inj : Function.Injective (@send Axis) := by
  intro m n h
  cases m <;> cases n <;> simp_all [send]

noncomputable def readKey : Sample Axis → Key Axis := Function.invFun send
@[simp] theorem read_send (m : Key Axis) : readKey (send m) = m :=
  Function.leftInverse_invFun send_inj m

noncomputable def frac : Tab Axis := fun U₀ g =>
  ((if g = bit (pair (readKey U₀)).1 then 1 else 0) +
   (if g = bit (pair (readKey U₀)).2 then 1 else 0)) / 2

theorem fixed : frac {(d,true)} (bit P) = 1 := by
  change frac (send (some (d,true))) (bit P) = 1
  norm_num [frac,pair]

theorem evaluate (m : Key Axis) (g : (Axis → Bool) → ℝ) :
    (∑ h, g h * frac (send m) h) =
       (g (bit (pair m).1) + g (bit (pair m).2)) / 2 := by
  simp [frac, ← mul_div_assoc, mul_add, mul_ite, ← sum_div, sum_add_distrib]

def count (s : Sample Axis) (m : Key Axis) : ℕ :=
  (if ∀ z ∈ s, bit (pair m).1 z.1 = z.2 then 1 else 0) +
  (if ∀ z ∈ s, bit (pair m).2 z.1 = z.2 then 1 else 0)

def allowed (s : Sample Axis) : Finset (Key Axis) :=
  univ.filter fun m => send m ⊆ s

theorem keys (s : Sample Axis) :
    (allowed s).image send = s.powerset.filter (fun U₀ => U₀.card ≤ 1) := by
  ext u
  simp only [mem_image, allowed, mem_filter, mem_univ, true_and, mem_powerset]
  constructor
  · rintro ⟨m,h,rfl⟩
    exact ⟨h,by cases m <;> simp [send]⟩
  · rintro ⟨h,e⟩
    rcases Nat.eq_zero_or_pos u.card with hz|hp
    · have hu := card_eq_zero.mp hz
      subst u
      exact ⟨none,h,rfl⟩
    · obtain ⟨z,rfl⟩ := card_eq_one.mp (show u.card = 1 by omega)
      exact ⟨some z,h,rfl⟩

theorem row_eval (s : Sample Axis) (m : Key Axis) :
    (∑ h, if fits s h then frac (send m) h else 0) = (count s m : ℝ) / 2 := by
  simpa [ite_mul, count, fits] using
    evaluate m (fun h => if fits s h then 1 else 0)

theorem as_obs (s : Sample Axis) (hs : realS H s) : ∃ v D, s = obs bit v D := by
  obtain ⟨_,⟨v,rfl⟩,hs⟩ := hs
  refine ⟨v,s.image Prod.fst,?_⟩
  ext ⟨i,t⟩
  rw [mem_obs]
  constructor
  · intro h
    exact ⟨mem_image_of_mem Prod.fst h,hs (i,t) h⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨⟨j,e⟩,hj,hh⟩ := mem_image.mp h
    change j = i at hh
    subst j
    exact (show bit v i = e from hs _ hj).symm ▸ hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem counts : ∀ v D, 2 ≤ ∑ m ∈ allowed (obs bit v D), count (obs bit v D) m := by
  intro v
  cases v <;> decide +kernel

theorem feasible : W H 1 frac := by
  refine ⟨?_,?_,?_⟩
  · intro u g
    unfold frac
    positivity
  · intro u
    norm_num [frac,← sum_div,sum_add_distrib]
  · intro s hs
    rw [← keys, sum_image send_inj.injOn]
    refine le_trans (b := ∑ m ∈ allowed s, (count s m : ℝ) / 2) ?_ ?_
    · rw [← sum_div, ← Nat.cast_sum, le_div_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
      obtain ⟨v,D,rfl⟩ := as_obs s hs
      exact_mod_cast counts v D
    · apply le_of_eq
      refine sum_congr rfl ?_
      intro m _
      rw [← row_eval]
      -- The imported generic definition enumerates functions using classical
      -- decidable equality on Axis. Our concrete enumeration is equivalent.
      refine sum_congr ?_ ?_
      · exact congrArg (@Finset.univ (Axis → Bool)) (Subsingleton.elim _ _)
      intro h _
      split_ifs <;> rfl

theorem separation : (∃ w, W H 1 w) ∧ ¬ Comp H 1 :=
  ⟨⟨frac,feasible⟩, no_comp⟩

theorem maximal_separation :
    (∃ w, W H 1 w ∧ ∀ z, W H 1 z → ∀ u g, 0 < z u g → 0 < w u g) ∧ ¬ Comp H 1 :=
  ⟨Conjectures.SampleCompression.MaximumFeasibleTableSupport Axis H 1 separation.1, no_comp⟩

#print axioms fixed
#print axioms feasible
#print axioms maximal_separation
end DeskSeparation
