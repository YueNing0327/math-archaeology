import JointEntropy.CellsEleven0
import JointEntropy.CellsEleven1
import JointEntropy.CellsEleven2
import JointEntropy.CellsEleven3
import JointEntropy.CellsEleven4
import Mathlib.Tactic.FinCases

namespace JointEntropy.Cert

theorem tall_eleven_checked (j : Fin 30) :
    Covered (tall (q 1377)) (dyadic j.val) (bounds 5000 6070) := by
  fin_cases j
  · exact tall_eleven_checked_0
  · exact tall_eleven_checked_1
  · exact tall_eleven_checked_2
  · exact tall_eleven_checked_3
  · exact tall_eleven_checked_4
  · exact tall_eleven_checked_5
  · exact tall_eleven_checked_6
  · exact tall_eleven_checked_7
  · exact tall_eleven_checked_8
  · exact tall_eleven_checked_9
  · exact tall_eleven_checked_10
  · exact tall_eleven_checked_11
  · exact tall_eleven_checked_12
  · exact tall_eleven_checked_13
  · exact tall_eleven_checked_14
  · exact tall_eleven_checked_15
  · exact tall_eleven_checked_16
  · exact tall_eleven_checked_17
  · exact tall_eleven_checked_18
  · exact tall_eleven_checked_19
  · exact tall_eleven_checked_20
  · exact tall_eleven_checked_21
  · exact tall_eleven_checked_22
  · exact tall_eleven_checked_23
  · exact tall_eleven_checked_24
  · exact tall_eleven_checked_25
  · exact tall_eleven_checked_26
  · exact tall_eleven_checked_27
  · exact tall_eleven_checked_28
  · exact tall_eleven_checked_29

end JointEntropy.Cert
