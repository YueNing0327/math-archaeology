/-
SPDX-License-Identifier: Apache-2.0
Soundness of the finite dual search by structural induction.
A pivot schedule is untrusted data. A wrongly selected pivot,
unverified branch or invalid child cannot certify the result.
Developed with OpenAI Codex.
-/
import GameData

open Finset PI8AProofPI8Reduction
namespace DeskLift.Cert
open DeskSeparation (Axis Key send)
open DeskLift.Twenty (keyIndex)

theorem fan_sound {f : Nat} {call : Nat → Nat → Nat → Bool} {ms : List (Nat × Nat)}
    {n j v : Nat} (pass : fan f call ms n) (move : (j,v) ∈ ms)
    (free : f.testBit j) : ∃ i, call i j v := by
  induction ms generalizing n with
  | nil => simp at move
  | cons x xs ih =>
    obtain ⟨k,b⟩ := x
    rw [fan] at pass
    rcases List.mem_cons.mp move with e|inTail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [ite_eq_left free] at pass
      exact ⟨n,(Bool.and_eq_true _ _ |>.mp pass).1⟩
    · split at pass
      · exact ih (Bool.and_eq_true _ _ |>.mp pass).2 inTail
      · exact ih pass inTail

theorem removed {n i j : Nat} (hi : n.testBit i)
    (h : (n ^^^ (1 <<< i)).testBit j) : n.testBit j ∧ j ≠ i := by
  rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
  by_cases ij : j = i
  · subst j
    simp [hi] at h
  · exact ⟨by simpa [Ne.symm ij] using h,ij⟩

theorem retained {n i j : Nat} (h : n.testBit j) (ne : j ≠ i) :
    (n ^^^ (1 <<< i)).testBit j := by
  rw [Nat.testBit_xor,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
  simp [Ne.symm ne,h]

/-- At a node, every required row which is not paid for by the loss
set L must be covered by a message which is still free. -/
def Possible (d : Decoder Axis) (r f c : Nat) : Prop :=
  ∃ L : Finset Row, (∑ i ∈ L, cost i.val) ≤ c ∧
    ∀ i : Row, r.testBit i.val → i ∉ L → ∃ k : Key Axis,
      f.testBit (keyIndex k).val ∧ matchKey k (d (send k)) i

set_option maxHeartbeats 1000000 in
theorem sound (d : Decoder Axis) {depth node r f c : Nat}
    (pass : impossible depth node r f c) : ¬ Possible d r f c := by
  induction depth generalizing node r f c with
  | zero => simp [impossible] at pass
  | succ t ih =>
    rw [impossible] at pass
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨⟨⟨bound,present⟩,skip⟩,branches⟩ := pass
    let p : Row := ⟨instruction node % 32,bound⟩
    have rp : r.testBit p.val := present
    rintro ⟨L,budget,cover⟩
    by_cases missed : p ∈ L
    · have le : cost p.val ≤ c :=
        (single_le_sum (f:=fun q : Row => cost q.val) (fun _ _ => Nat.zero_le _) missed).trans budget
      rw [ite_eq_left le] at skip
      refine ih skip ⟨L.erase p,?_,?_⟩
      · have total := add_sum_erase L (fun q => cost q.val) missed
        change (∑ q ∈ L.erase p, cost q.val) ≤ c - cost p.val
        omega
      · intro i hi out
        obtain ⟨hr,ne⟩ := removed rp hi
        exact cover i hr (fun im => out (mem_erase.mpr ⟨fun e => ne (congrArg Fin.val e), im⟩))
    · obtain ⟨k,free,hk⟩ := cover p rp missed
      obtain ⟨⟨j,v⟩,hm,idx,no⟩ := complete p k (d (send k)) hk
      change j = (keyIndex k).val at idx
      subst j
      obtain ⟨u,hu⟩ := fan_sound branches hm free
      refine ih hu ⟨L,budget,?_⟩
      intro i hi out
      rw [Nat.testBit_and,Bool.and_eq_true] at hi
      obtain ⟨k',h',fit⟩ := cover i hi.1 out
      refine ⟨k',retained h' ?_,fit⟩
      intro eq
      have kk : k' = k := index_inj eq
      exact no i hi.2 (kk ▸ fit)

open scoped Classical in
theorem initial (d : Decoder Axis)
    (small : (∑ i : Row, if Hit d (probe i) then 0 else cost i.val) ≤ 3) :
    Possible d 268435455 511 3 := by
  refine ⟨univ.filter (fun i => ¬ Hit d (probe i)),?_,?_⟩
  · rw [sum_filter]
    simpa only [ite_not] using small
  · intro i _ hi
    have win : Hit d (probe i) := by simpa using hi
    obtain ⟨m,hm,hf⟩ := win
    obtain ⟨sub,card⟩ := mem_avail.mp hm
    rcases Nat.eq_zero_or_pos m.card with hz|hp
    · have e := card_eq_zero.mp hz
      subst m
      exact ⟨none,all_keys _,sub,hf⟩
    · unfold cap at card
      obtain ⟨z,rfl⟩ := card_eq_one.mp (show m.card = 1 by omega)
      exact ⟨some z,all_keys _,sub,hf⟩

end DeskLift.Cert
