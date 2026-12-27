import JointEntropy.CellsCross0
import JointEntropy.CellsCross1
import JointEntropy.CellsCross2
import JointEntropy.CellsCross3
import JointEntropy.CellsCross4
import JointEntropy.CellsCross5
import JointEntropy.CellsCross6
import JointEntropy.CellsCross7
import JointEntropy.CellsCross8
import JointEntropy.CellsCross9
import JointEntropy.CellsCross10
import JointEntropy.CellsCross11
import JointEntropy.CellsCross12
import JointEntropy.CellsCross13
import JointEntropy.CellsCross14
import JointEntropy.CellsCross15
import JointEntropy.CellsCross16
import JointEntropy.CellsCross17
import JointEntropy.CellsCross18
import JointEntropy.CellsCross19
import JointEntropy.CellsCross20
import JointEntropy.CellsCross21
import JointEntropy.CellsCross22

namespace JointEntropy.Cross.Check
open JointEntropy.Cert

theorem high_0_0_left_left_left_right_left_left_left_left_right_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right (bounds 0 1000).left.left.left.right.left.left.right :=
  Covered.splitZ high_0_0_left_left_left_right_left_left_left_left_right_right_left high_0_0_left_left_left_right_left_left_left_left_right_right_right

theorem high_0_0_left_left_left_right_left_left_left_left_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right (bounds 0 1000).left.left.left.right.left.left :=
  Covered.splitP high_0_0_left_left_left_right_left_left_left_left_right_left high_0_0_left_left_left_right_left_left_left_left_right_right

theorem high_0_0_left_left_left_right_left_left_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left (bounds 0 1000).left.left.left.right.left.left :=
  Covered.splitZ high_0_0_left_left_left_right_left_left_left_left_left high_0_0_left_left_left_right_left_left_left_left_right

theorem high_0_0_left_left_left_right_left_left_left_right_right_left_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left.left (bounds 0 1000).left.left.left.right.left.right.left :=
  Covered.splitP high_0_0_left_left_left_right_left_left_left_right_right_left_left_left_left high_0_0_left_left_left_right_left_left_left_right_right_left_left_left_right

theorem high_0_0_left_left_left_right_left_left_left_right_right_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left (bounds 0 1000).left.left.left.right.left.right.left :=
  Covered.splitZ high_0_0_left_left_left_right_left_left_left_right_right_left_left_left high_0_0_left_left_left_right_left_left_left_right_right_left_left_right

theorem high_0_0_left_left_left_right_left_left_left_right_right_left_right_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left.left (bounds 0 1000).left.left.left.right.left.right.right :=
  Covered.splitP high_0_0_left_left_left_right_left_left_left_right_right_left_right_left_left high_0_0_left_left_left_right_left_left_left_right_right_left_right_left_right

theorem high_0_0_left_left_left_right_left_left_left_right_right_left_right_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left.right (bounds 0 1000).left.left.left.right.left.right.right :=
  Covered.splitP high_0_0_left_left_left_right_left_left_left_right_right_left_right_right_left high_0_0_left_left_left_right_left_left_left_right_right_left_right_right_right

theorem high_0_0_left_left_left_right_left_left_left_right_right_left_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left (bounds 0 1000).left.left.left.right.left.right.right :=
  Covered.splitZ high_0_0_left_left_left_right_left_left_left_right_right_left_right_left high_0_0_left_left_left_right_left_left_left_right_right_left_right_right

theorem high_0_0_left_left_left_right_left_left_left_right_right_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left (bounds 0 1000).left.left.left.right.left.right :=
  Covered.splitP high_0_0_left_left_left_right_left_left_left_right_right_left_left high_0_0_left_left_left_right_left_left_left_right_right_left_right

theorem high_0_0_left_left_left_right_left_left_left_right_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right (bounds 0 1000).left.left.left.right.left.right :=
  Covered.splitZ high_0_0_left_left_left_right_left_left_left_right_right_left high_0_0_left_left_left_right_left_left_left_right_right_right

theorem high_0_0_left_left_left_right_left_left_left_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left (bounds 0 1000).left.left.left.right.left.right :=
  Covered.splitZ high_0_0_left_left_left_right_left_left_left_right_left high_0_0_left_left_left_right_left_left_left_right_right

theorem high_0_0_left_left_left_right_left_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left (bounds 0 1000).left.left.left.right.left :=
  Covered.splitP high_0_0_left_left_left_right_left_left_left_left high_0_0_left_left_left_right_left_left_left_right

theorem high_0_0_left_left_left_right_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left (bounds 0 1000).left.left.left.right.left :=
  Covered.splitZ high_0_0_left_left_left_right_left_left_left high_0_0_left_left_left_right_left_left_right

theorem high_0_0_left_left_left_right_left_right_left_left_right_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left (bounds 0 1000).left.left.left.right.right.left.left :=
  Covered.splitZ high_0_0_left_left_left_right_left_right_left_left_right_left_left_left high_0_0_left_left_left_right_left_right_left_left_right_left_left_right

theorem high_0_0_left_left_left_right_left_right_left_left_right_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right.left (bounds 0 1000).left.left.left.right.right.left :=
  Covered.splitP high_0_0_left_left_left_right_left_right_left_left_right_left_left high_0_0_left_left_left_right_left_right_left_left_right_left_right

theorem high_0_0_left_left_left_right_left_right_left_left_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left.right (bounds 0 1000).left.left.left.right.right.left :=
  Covered.splitZ high_0_0_left_left_left_right_left_right_left_left_right_left high_0_0_left_left_left_right_left_right_left_left_right_right

theorem high_0_0_left_left_left_right_left_right_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left (bounds 0 1000).left.left.left.right.right.left :=
  Covered.splitZ high_0_0_left_left_left_right_left_right_left_left_left high_0_0_left_left_left_right_left_right_left_left_right

theorem high_0_0_left_left_left_right_left_right_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left.left (bounds 0 1000).left.left.left.right.right :=
  Covered.splitP high_0_0_left_left_left_right_left_right_left_left high_0_0_left_left_left_right_left_right_left_right

theorem high_0_0_left_left_left_right_left_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left (bounds 0 1000).left.left.left.right.right :=
  Covered.splitZ high_0_0_left_left_left_right_left_right_left high_0_0_left_left_left_right_left_right_right

theorem high_0_0_left_left_left_right_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left (bounds 0 1000).left.left.left.right :=
  Covered.splitP high_0_0_left_left_left_right_left_left high_0_0_left_left_left_right_left_right

theorem high_0_0_left_left_left_right : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left.left.right :=
  Covered.splitZ high_0_0_left_left_left_right_left high_0_0_left_left_left_right_right

theorem high_0_0_left_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left.left :=
  Covered.splitP high_0_0_left_left_left_left high_0_0_left_left_left_right

theorem high_0_0_left_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left :=
  Covered.splitP high_0_0_left_left_left high_0_0_left_left_right

theorem high_0_0_left : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left :=
  Covered.splitP high_0_0_left_left high_0_0_left_right

theorem high_0_0 : Covered (test (q 0) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000) :=
  Covered.splitP high_0_0_left high_0_0_right

theorem high_1_0_left_left_left_left_right_left : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left (bounds 0 1000).left.left.left.left.right :=
  Covered.splitP high_1_0_left_left_left_left_right_left_left high_1_0_left_left_left_left_right_left_right

theorem high_1_0_left_left_left_left_right : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left.left.left.right :=
  Covered.splitZ high_1_0_left_left_left_left_right_left high_1_0_left_left_left_left_right_right

theorem high_1_0_left_left_left_left : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left.left.left :=
  Covered.splitP high_1_0_left_left_left_left_left high_1_0_left_left_left_left_right

theorem high_1_0_left_left_left_right_left : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000).left (bounds 0 1000).left.left.left.right :=
  Covered.splitP high_1_0_left_left_left_right_left_left high_1_0_left_left_left_right_left_right

theorem high_1_0_left_left_left_right : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left.left.right :=
  Covered.splitZ high_1_0_left_left_left_right_left high_1_0_left_left_left_right_right

theorem high_1_0_left_left_left : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left.left :=
  Covered.splitP high_1_0_left_left_left_left high_1_0_left_left_left_right

theorem high_1_0_left_left : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left.left :=
  Covered.splitP high_1_0_left_left_left high_1_0_left_left_right

theorem high_1_0_left : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000).left :=
  Covered.splitP high_1_0_left_left high_1_0_left_right

theorem high_1_0 : Covered (test (q 1000) (q 1000) (q 680) (q 1000/q 16000) (q 500)) (bounds 0 1000) (bounds 0 1000) :=
  Covered.splitP high_1_0_left high_1_0_right

theorem high_1_1_left : Covered (test (q 1000) (q 830) (q 710) (q 500) (q 710)) (bounds 0 1000) (bounds 0 1000).left :=
  Covered.splitP high_1_1_left_left high_1_1_left_right

theorem high_1_1 : Covered (test (q 1000) (q 830) (q 710) (q 500) (q 710)) (bounds 0 1000) (bounds 0 1000) :=
  Covered.splitP high_1_1_left high_1_1_right

end JointEntropy.Cross.Check
