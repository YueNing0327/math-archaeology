import JointEntropy.CellsHexKernel0
import JointEntropy.CellsHexKernel1
import JointEntropy.CellsHexKernel2
import JointEntropy.CellsHexKernel3
import JointEntropy.CellsHexKernel4
import JointEntropy.CellsHexKernel5
import JointEntropy.CellsHexKernel6
import JointEntropy.CellsHexKernel7
import JointEntropy.CellsHexKernel8
import JointEntropy.CellsHexKernel9
import JointEntropy.CellsHexKernel10
import JointEntropy.CellsHexKernel11
import JointEntropy.CellsHexKernel12
import JointEntropy.CellsHexKernel13
import JointEntropy.CellsHexKernel14
import JointEntropy.CellsHexKernel15

namespace JointEntropy.Hex.Check
open JointEntropy.Cert

theorem table_0_l_r_r_r : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).left.right.right.right exponents :=
  Covered.splitZ table_0_l_r_r_r_l table_0_l_r_r_r_r

theorem table_0_l_r_r : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).left.right.right exponents :=
  Covered.splitZ table_0_l_r_r_l table_0_l_r_r_r

theorem table_0_l_r : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).left.right exponents :=
  Covered.splitZ table_0_l_r_l table_0_l_r_r

theorem table_0_l : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).left exponents :=
  Covered.splitZ table_0_l_l table_0_l_r

theorem table_0_r_l_l_l_r_r : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).right.left.left.left.right.right exponents :=
  Covered.splitZ table_0_r_l_l_l_r_r_l table_0_r_l_l_l_r_r_r

theorem table_0_r_l_l_l_r : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).right.left.left.left.right exponents :=
  Covered.splitZ table_0_r_l_l_l_r_l table_0_r_l_l_l_r_r

theorem table_0_r_l_l_l : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).right.left.left.left exponents :=
  Covered.splitZ table_0_r_l_l_l_l table_0_r_l_l_l_r

theorem table_0_r_l_l_r : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).right.left.left.right exponents :=
  Covered.splitZ table_0_r_l_l_r_l table_0_r_l_l_r_r

theorem table_0_r_l_l : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).right.left.left exponents :=
  Covered.splitZ table_0_r_l_l_l table_0_r_l_l_r

theorem table_0_r_l : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).right.left exponents :=
  Covered.splitZ table_0_r_l_l table_0_r_l_r

theorem table_0_r : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900).right exponents :=
  Covered.splitZ table_0_r_l table_0_r_r

theorem table_0 : Covered (kernelTest false (q 0) (q 623) (q 690)) (bounds 1 900) exponents :=
  Covered.splitZ table_0_l table_0_r

theorem table_1_l_r_l_l : Covered (kernelTest false (q 2000) (q 509) (q 550)) (bounds 1 900).left.right.left.left exponents :=
  Covered.splitZ table_1_l_r_l_l_l table_1_l_r_l_l_r

theorem table_1_l_r_l_r : Covered (kernelTest false (q 2000) (q 509) (q 550)) (bounds 1 900).left.right.left.right exponents :=
  Covered.splitZ table_1_l_r_l_r_l table_1_l_r_l_r_r

theorem table_1_l_r_l : Covered (kernelTest false (q 2000) (q 509) (q 550)) (bounds 1 900).left.right.left exponents :=
  Covered.splitZ table_1_l_r_l_l table_1_l_r_l_r

theorem table_1_l_r : Covered (kernelTest false (q 2000) (q 509) (q 550)) (bounds 1 900).left.right exponents :=
  Covered.splitZ table_1_l_r_l table_1_l_r_r

theorem table_1_l : Covered (kernelTest false (q 2000) (q 509) (q 550)) (bounds 1 900).left exponents :=
  Covered.splitZ table_1_l_l table_1_l_r

theorem table_1 : Covered (kernelTest false (q 2000) (q 509) (q 550)) (bounds 1 900) exponents :=
  Covered.splitZ table_1_l table_1_r

theorem table_2_l_r_l_l_r : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900).left.right.left.left.right exponents :=
  Covered.splitZ table_2_l_r_l_l_r_l table_2_l_r_l_l_r_r

theorem table_2_l_r_l_l : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900).left.right.left.left exponents :=
  Covered.splitZ table_2_l_r_l_l_l table_2_l_r_l_l_r

theorem table_2_l_r_l_r_l : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900).left.right.left.right.left exponents :=
  Covered.splitZ table_2_l_r_l_r_l_l table_2_l_r_l_r_l_r

theorem table_2_l_r_l_r : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900).left.right.left.right exponents :=
  Covered.splitZ table_2_l_r_l_r_l table_2_l_r_l_r_r

theorem table_2_l_r_l : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900).left.right.left exponents :=
  Covered.splitZ table_2_l_r_l_l table_2_l_r_l_r

theorem table_2_l_r : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900).left.right exponents :=
  Covered.splitZ table_2_l_r_l table_2_l_r_r

theorem table_2_l : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900).left exponents :=
  Covered.splitZ table_2_l_l table_2_l_r

theorem table_2 : Covered (kernelTest false (q 2500) (q 535) (q 570)) (bounds 1 900) exponents :=
  Covered.splitZ table_2_l table_2_r

theorem table_3_l_r_l_r : Covered (kernelTest false (q 3000) (q 554) (q 580)) (bounds 1 900).left.right.left.right exponents :=
  Covered.splitZ table_3_l_r_l_r_l table_3_l_r_l_r_r

theorem table_3_l_r_l : Covered (kernelTest false (q 3000) (q 554) (q 580)) (bounds 1 900).left.right.left exponents :=
  Covered.splitZ table_3_l_r_l_l table_3_l_r_l_r

theorem table_3_l_r : Covered (kernelTest false (q 3000) (q 554) (q 580)) (bounds 1 900).left.right exponents :=
  Covered.splitZ table_3_l_r_l table_3_l_r_r

theorem table_3_l : Covered (kernelTest false (q 3000) (q 554) (q 580)) (bounds 1 900).left exponents :=
  Covered.splitZ table_3_l_l table_3_l_r

theorem table_3 : Covered (kernelTest false (q 3000) (q 554) (q 580)) (bounds 1 900) exponents :=
  Covered.splitZ table_3_l table_3_r

theorem table_4_l_r : Covered (kernelTest false (q 3500) (q 570) (q 580)) (bounds 1 900).left.right exponents :=
  Covered.splitZ table_4_l_r_l table_4_l_r_r

theorem table_4_l : Covered (kernelTest false (q 3500) (q 570) (q 580)) (bounds 1 900).left exponents :=
  Covered.splitZ table_4_l_l table_4_l_r

theorem table_4 : Covered (kernelTest false (q 3500) (q 570) (q 580)) (bounds 1 900) exponents :=
  Covered.splitZ table_4_l table_4_r

theorem table_5_l_r : Covered (kernelTest false (q 4000) (q 580) (q 590)) (bounds 1 900).left.right exponents :=
  Covered.splitZ table_5_l_r_l table_5_l_r_r

theorem table_5_l : Covered (kernelTest false (q 4000) (q 580) (q 590)) (bounds 1 900).left exponents :=
  Covered.splitZ table_5_l_l table_5_l_r

theorem table_5 : Covered (kernelTest false (q 4000) (q 580) (q 590)) (bounds 1 900) exponents :=
  Covered.splitZ table_5_l table_5_r

theorem table_6_l : Covered (kernelTest false (q 5000) (q 595) (q 610)) (bounds 1 900).left exponents :=
  Covered.splitZ table_6_l_l table_6_l_r

theorem table_6 : Covered (kernelTest false (q 5000) (q 595) (q 610)) (bounds 1 900) exponents :=
  Covered.splitZ table_6_l table_6_r

theorem table_7_l_l_l_r_l_r : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900).left.left.left.right.left.right exponents :=
  Covered.splitZ table_7_l_l_l_r_l_r_l table_7_l_l_l_r_l_r_r

theorem table_7_l_l_l_r_l : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900).left.left.left.right.left exponents :=
  Covered.splitZ table_7_l_l_l_r_l_l table_7_l_l_l_r_l_r

theorem table_7_l_l_l_r_r : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900).left.left.left.right.right exponents :=
  Covered.splitZ table_7_l_l_l_r_r_l table_7_l_l_l_r_r_r

theorem table_7_l_l_l_r : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900).left.left.left.right exponents :=
  Covered.splitZ table_7_l_l_l_r_l table_7_l_l_l_r_r

theorem table_7_l_l_l : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900).left.left.left exponents :=
  Covered.splitZ table_7_l_l_l_l table_7_l_l_l_r

theorem table_7_l_l : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900).left.left exponents :=
  Covered.splitZ table_7_l_l_l table_7_l_l_r

theorem table_7_l : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900).left exponents :=
  Covered.splitZ table_7_l_l table_7_l_r

theorem table_7 : Covered (kernelTest true (q 0) (q 974) (q 400)) (bounds 1 900) exponents :=
  Covered.splitZ table_7_l table_7_r

end JointEntropy.Hex.Check
