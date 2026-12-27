import JointEntropy.CellsTen0
import JointEntropy.CellsTen1
import JointEntropy.CellsTen2
import JointEntropy.CellsTen3
import JointEntropy.CellsTen4
import JointEntropy.CellsTen5
import JointEntropy.CellsTen6
import JointEntropy.CellsTen7
import JointEntropy.CellsTen8
import JointEntropy.CellsTen9
import JointEntropy.CellsTen10
import JointEntropy.CellsTen11
import JointEntropy.CellsTen12
import JointEntropy.CellsTen13
import JointEntropy.CellsTen14
import JointEntropy.CellsTen15
import Mathlib.Tactic.FinCases

namespace JointEntropy.Cert

theorem tall_ten_checked (j : Fin 30) :
    Covered (tall (q 1431)) (dyadic j.val) (bounds 6208 6210) := by
  fin_cases j
  · exact tall_ten_checked_0
  · exact tall_ten_checked_1
  · exact tall_ten_checked_2
  · exact tall_ten_checked_3
  · exact tall_ten_checked_4
  · exact tall_ten_checked_5
  · exact tall_ten_checked_6
  · exact tall_ten_checked_7
  · exact tall_ten_checked_8
  · exact tall_ten_checked_9
  · exact tall_ten_checked_10
  · exact tall_ten_checked_11
  · exact tall_ten_checked_12
  · exact tall_ten_checked_13
  · exact tall_ten_checked_14
  · exact tall_ten_checked_15
  · exact tall_ten_checked_16
  · exact tall_ten_checked_17
  · exact tall_ten_checked_18
  · exact tall_ten_checked_19
  · exact tall_ten_checked_20
  · exact tall_ten_checked_21
  · exact tall_ten_checked_22
  · exact tall_ten_checked_23
  · exact tall_ten_checked_24
  · exact tall_ten_checked_25
  · exact tall_ten_checked_26
  · exact tall_ten_checked_27
  · exact tall_ten_checked_28
  · exact tall_ten_checked_29

end JointEntropy.Cert
