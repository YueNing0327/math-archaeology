/-
SPDX-License-Identifier: Apache-2.0
The 28 tests of the dual certificate. All arc masks are checked for sound
dominance, universally over the 16 decoder outputs and all nine messages.
Developed with OpenAI Codex.
-/
import Schedule
import Twenty

open Finset PI8AProofPI8Reduction
namespace DeskLift.Cert
open DeskSeparation Axis Word
open DeskLift.Twenty (keyIndex)

abbrev Row := Fin 28

def probe : Row → Y Axis :=
-- BEGIN ROWS
![
  {(a,false), (b,false), (c,false), (d,false)},
  {(a,false), (b,false), (c,false), (d,true)},
  {(a,false), (b,false), (c,true), (d,false)},
  {(a,true), (b,false), (c,true), (d,true)},
  {(a,true), (b,true), (c,true), (d,true)},
  {(a,false), (b,false), (c,true)},
  {(a,false), (b,false), (d,true)},
  {(a,false), (b,true), (c,false)},
  {(a,false), (b,true), (c,true)},
  {(a,false), (b,true), (d,false)},
  {(a,false), (b,true), (d,true)},
  {(a,false), (c,false), (d,true)},
  {(a,false), (c,true), (d,false)},
  {(a,false), (c,true), (d,true)},
  {(a,true), (b,false), (c,false)},
  {(a,true), (b,false), (c,true)},
  {(a,true), (b,false), (d,false)},
  {(a,true), (b,false), (d,true)},
  {(a,true), (b,true), (c,true)},
  {(a,true), (b,true), (d,true)},
  {(a,true), (c,false), (d,true)},
  {(a,true), (c,true), (d,false)},
  {(a,false), (b,false)},
  {(a,true), (b,true)},
  {(b,true), (c,false)},
  {(b,true), (d,false)},
  {(c,false), (d,false)},
  {(c,true), (d,true)}]
-- END ROWS

def matchKey (k : Key Axis) (g : F Axis) (i : Row) : Prop :=
  send k ⊆ probe i ∧ fits (probe i) g

instance matchDec (k : Key Axis) (g : F Axis) (i : Row) :
    Decidable (matchKey k g i) := by
  unfold matchKey fits
  infer_instance

def extOK (k : Key Axis) (g : F Axis) (mv : Nat × Nat) : Prop :=
  mv.1 = (keyIndex k).val ∧ ∀ r : Row, mv.2.testBit r.val → ¬ matchKey k g r

instance extDec (k : Key Axis) (g : F Axis) (mv : Nat × Nat) :
    Decidable (extOK k g mv) := by unfold extOK; infer_instance

theorem index_inj : Function.Injective (fun k => (keyIndex k).val) := by
  have h : ∀ x y, (keyIndex x).val = (keyIndex y).val → x = y := by decide
  exact fun _ _ e => h _ _ e

set_option maxRecDepth 16384 in
set_option maxHeartbeats 60000000 in
theorem complete : ∀ i : Row, ∀ k : Key Axis, ∀ g : F Axis,
    matchKey k g i → ∃ mv ∈ moves i.val, extOK k g mv := by
  decide +kernel

theorem realizable (i : Row) : realS H (probe i) := by
  have all : ∀ r : Row, ∃ v : Word, ∀ z ∈ probe r, bit v z.1 = z.2 := by decide +kernel
  obtain ⟨v,h⟩ := all i
  exact ⟨bit v,⟨v,rfl⟩,h⟩

theorem totalCost : (∑ i : Row, cost i.val) = 80 := by decide +kernel
theorem all_rows : ∀ i : Row, (268435455 : Nat).testBit i.val := by decide +kernel
theorem all_keys : ∀ k : Key Axis, (511 : Nat).testBit (keyIndex k).val := by decide +kernel

end DeskLift.Cert
