import JointEntropy.CellsNine0
import JointEntropy.CellsNine1
import JointEntropy.CellsNine2
import JointEntropy.CellsNine3
import JointEntropy.CellsNine4
import JointEntropy.CellsNine5
import JointEntropy.CellsNine6
import JointEntropy.CellsNine7
import Mathlib.Tactic.FinCases

namespace JointEntropy.Nine.Check
open JointEntropy.Cert

theorem tall_checked (j : Fin 36) :
    Covered tall (dyadic9 j.val) (bounds 6409 6410) := by
  fin_cases j
  · exact tall_checked_0
  · exact tall_checked_1
  · exact tall_checked_2
  · exact tall_checked_3
  · exact tall_checked_4
  · exact tall_checked_5
  · exact tall_checked_6
  · exact tall_checked_7
  · exact tall_checked_8
  · exact tall_checked_9
  · exact tall_checked_10
  · exact tall_checked_11
  · exact tall_checked_12
  · exact tall_checked_13
  · exact tall_checked_14
  · exact tall_checked_15
  · exact tall_checked_16
  · exact tall_checked_17
  · exact tall_checked_18
  · exact tall_checked_19
  · exact tall_checked_20
  · exact tall_checked_21
  · exact tall_checked_22
  · exact tall_checked_23
  · exact tall_checked_24
  · exact tall_checked_25
  · exact tall_checked_26
  · exact tall_checked_27
  · exact tall_checked_28
  · exact tall_checked_29
  · exact tall_checked_30
  · exact tall_checked_31
  · exact tall_checked_32
  · exact tall_checked_33
  · exact tall_checked_34
  · exact tall_checked_35

end JointEntropy.Nine.Check
