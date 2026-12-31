/-
SPDX-License-Identifier: Apache-2.0
Split the 45,680-node search at the first test. Five smaller reductions
are verified independently; the logical root is proved below.
Developed with OpenAI Codex.
-/
import GameBound

namespace DeskLift.Cert
open DeskSeparation (Axis)
open DeskLift.Twenty (keyIndex)
set_option maxRecDepth 16384
set_option maxHeartbeats 80000000

private theorem branch1 : impossible 12 1 197132286 510 3 = true := by decide +kernel
private theorem branch2 : impossible 12 2 264241150 509 3 = true := by decide +kernel
private theorem branch3 : impossible 12 3 264241150 503 3 = true := by decide +kernel
private theorem branch4 : impossible 12 4 201326590 479 3 = true := by decide +kernel
private theorem branch5 : impossible 12 5 201326590 383 3 = true := by decide +kernel

private theorem first (d : Decoder Axis) (j v : Nat) (h : (j,v) ∈ moves 0) :
    ¬ Possible d (268435455 &&& v) (511 ^^^ (1 <<< j)) 3 := by
  have e : moves 0 = [(0,197132286),(1,264241150),(3,264241150),
      (5,201326590),(7,201326590)] := by decide
  rw [e] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h <;> cases h
  · exact sound d branch1
  · exact sound d branch2
  · exact sound d branch3
  · exact sound d branch4
  · exact sound d branch5

theorem root (d : Decoder Axis) : ¬ Possible d 268435455 511 3 := by
  rintro ⟨L,budget,cover⟩
  have need : (0 : Row) ∉ L := by
    intro miss
    have h := (Finset.single_le_sum (f:=fun q : Row => cost q.val)
        (fun _ _ => Nat.zero_le _) miss).trans budget
    exact (by decide : ¬ cost (0:Row).val ≤ 3) h
  obtain ⟨k,_,hk⟩ := cover 0 (all_rows _) need
  obtain ⟨⟨j,v⟩,hm,idx,no⟩ := complete 0 k (d (DeskSeparation.send k)) hk
  change j = (keyIndex k).val at idx
  subst j
  refine first d _ v hm ⟨L,budget,?_⟩
  intro i hi out
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  obtain ⟨k',h',fit⟩ := cover i hi.1 out
  refine ⟨k',retained h' ?_,fit⟩
  intro eq
  have kk : k' = k := index_inj eq
  exact no i hi.2 (kk ▸ fit)

end DeskLift.Cert
