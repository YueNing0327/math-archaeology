import JointEntropy.CellsHexReserve0
import JointEntropy.CellsHexReserve1
import JointEntropy.CellsHexReserve2
import JointEntropy.CellsHexReserve3
import JointEntropy.CellsHexReserve4
import JointEntropy.CellsHexReserve5
import JointEntropy.CellsHexReserve6
import JointEntropy.CellsHexReserve7
import JointEntropy.CellsHexReserve8
import JointEntropy.CellsHexReserve9

namespace JointEntropy.Hex.ReserveMid
open JointEntropy.Cert

theorem certifiedLRRLRL : Covered test (bounds 50 980).left.right.right.left.right.left (q 0) :=
  Covered.splitZ certifiedLRRLRLL certifiedLRRLRLR

theorem certifiedLRRLR : Covered test (bounds 50 980).left.right.right.left.right (q 0) :=
  Covered.splitZ certifiedLRRLRL certifiedLRRLRR

theorem certifiedLRRL : Covered test (bounds 50 980).left.right.right.left (q 0) :=
  Covered.splitZ certifiedLRRLL certifiedLRRLR

theorem certifiedLRR : Covered test (bounds 50 980).left.right.right (q 0) :=
  Covered.splitZ certifiedLRRL certifiedLRRR

theorem certifiedLR : Covered test (bounds 50 980).left.right (q 0) :=
  Covered.splitZ certifiedLRL certifiedLRR

theorem certifiedL : Covered test (bounds 50 980).left (q 0) :=
  Covered.splitZ certifiedLL certifiedLR

theorem certifiedRR : Covered test (bounds 50 980).right.right (q 0) :=
  Covered.splitZ certifiedRRL certifiedRRR

theorem certifiedR : Covered test (bounds 50 980).right (q 0) :=
  Covered.splitZ certifiedRL certifiedRR

theorem certified : Covered test (bounds 50 980) (q 0) :=
  Covered.splitZ certifiedL certifiedR

end JointEntropy.Hex.ReserveMid
