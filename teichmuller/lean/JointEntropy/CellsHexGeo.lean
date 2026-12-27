import JointEntropy.CellsHexGeo0
import JointEntropy.CellsHexGeo1
import JointEntropy.CellsHexGeo2
import JointEntropy.CellsHexGeo3
import JointEntropy.CellsHexGeo4
import JointEntropy.CellsHexGeo5
import JointEntropy.CellsHexGeo6
import JointEntropy.CellsHexGeo7
import JointEntropy.CellsHexGeo8
import JointEntropy.CellsHexGeo9
import JointEntropy.CellsHexGeo10
import JointEntropy.CellsHexGeo11
import JointEntropy.CellsHexGeo12
import JointEntropy.CellsHexGeo13
import JointEntropy.CellsHexGeo14
import JointEntropy.CellsHexGeo15
import JointEntropy.CellsHexGeo16
import JointEntropy.CellsHexGeo17
import JointEntropy.CellsHexGeo18
import JointEntropy.CellsHexGeo19
import JointEntropy.CellsHexGeo20
import JointEntropy.CellsHexGeo21
import JointEntropy.CellsHexGeo22
import JointEntropy.CellsHexGeo23
import JointEntropy.CellsHexGeo24

namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert

private theorem patch_0_9_left_left : Tiled (row 0).tagged (q 9000) (row 0).R (row 0).m (q (row 0).last) (band (row 0).idx) (bounds 0 2000).left (road (row 0).tagged).left :=
  Tiled.bisY patch_0_9_left_left_left patch_0_9_left_left_right

private theorem patch_0_9_left : Tiled (row 0).tagged (q 9000) (row 0).R (row 0).m (q (row 0).last) (band (row 0).idx) (bounds 0 2000).left (road (row 0).tagged) :=
  Tiled.bisT patch_0_9_left_left patch_0_9_left_right

private theorem patch_0_9 : Tiled (row 0).tagged (q 9000) (row 0).R (row 0).m (q (row 0).last) (band (row 0).idx) (bounds 0 2000) (road (row 0).tagged) :=
  Tiled.bisY patch_0_9_left patch_0_9_right

private theorem patch_1_9_left_left_left_left_right : Tiled (row 1).tagged (q 9000) (row 1).R (row 1).m (q (row 1).last) (band (row 1).idx) (bounds 0 2000).left.left.right (road (row 1).tagged).left.left :=
  Tiled.bisT patch_1_9_left_left_left_left_right_left patch_1_9_left_left_left_left_right_right

private theorem patch_1_9_left_left_left_left : Tiled (row 1).tagged (q 9000) (row 1).R (row 1).m (q (row 1).last) (band (row 1).idx) (bounds 0 2000).left.left (road (row 1).tagged).left.left :=
  Tiled.bisY patch_1_9_left_left_left_left_left patch_1_9_left_left_left_left_right

private theorem patch_1_9_left_left_left : Tiled (row 1).tagged (q 9000) (row 1).R (row 1).m (q (row 1).last) (band (row 1).idx) (bounds 0 2000).left.left (road (row 1).tagged).left :=
  Tiled.bisT patch_1_9_left_left_left_left patch_1_9_left_left_left_right

private theorem patch_1_9_left_left : Tiled (row 1).tagged (q 9000) (row 1).R (row 1).m (q (row 1).last) (band (row 1).idx) (bounds 0 2000).left (road (row 1).tagged).left :=
  Tiled.bisY patch_1_9_left_left_left patch_1_9_left_left_right

private theorem patch_1_9_left : Tiled (row 1).tagged (q 9000) (row 1).R (row 1).m (q (row 1).last) (band (row 1).idx) (bounds 0 2000).left (road (row 1).tagged) :=
  Tiled.bisT patch_1_9_left_left patch_1_9_left_right

private theorem patch_1_9 : Tiled (row 1).tagged (q 9000) (row 1).R (row 1).m (q (row 1).last) (band (row 1).idx) (bounds 0 2000) (road (row 1).tagged) :=
  Tiled.bisY patch_1_9_left patch_1_9_right

private theorem patch_2_9_left_left_left_left : Tiled (row 2).tagged (q 9000) (row 2).R (row 2).m (q (row 2).last) (band (row 2).idx) (bounds 0 2000).left.left (road (row 2).tagged).left.left :=
  Tiled.bisY patch_2_9_left_left_left_left_left patch_2_9_left_left_left_left_right

private theorem patch_2_9_left_left_left : Tiled (row 2).tagged (q 9000) (row 2).R (row 2).m (q (row 2).last) (band (row 2).idx) (bounds 0 2000).left.left (road (row 2).tagged).left :=
  Tiled.bisT patch_2_9_left_left_left_left patch_2_9_left_left_left_right

private theorem patch_2_9_left_left : Tiled (row 2).tagged (q 9000) (row 2).R (row 2).m (q (row 2).last) (band (row 2).idx) (bounds 0 2000).left (road (row 2).tagged).left :=
  Tiled.bisY patch_2_9_left_left_left patch_2_9_left_left_right

private theorem patch_2_9_left : Tiled (row 2).tagged (q 9000) (row 2).R (row 2).m (q (row 2).last) (band (row 2).idx) (bounds 0 2000).left (road (row 2).tagged) :=
  Tiled.bisT patch_2_9_left_left patch_2_9_left_right

private theorem patch_2_9 : Tiled (row 2).tagged (q 9000) (row 2).R (row 2).m (q (row 2).last) (band (row 2).idx) (bounds 0 2000) (road (row 2).tagged) :=
  Tiled.bisY patch_2_9_left patch_2_9_right

private theorem patch_3_9_left_left_left_left_right : Tiled (row 3).tagged (q 9000) (row 3).R (row 3).m (q (row 3).last) (band (row 3).idx) (bounds 0 2000).left.left.right (road (row 3).tagged).left.left :=
  Tiled.bisT patch_3_9_left_left_left_left_right_left patch_3_9_left_left_left_left_right_right

private theorem patch_3_9_left_left_left_left : Tiled (row 3).tagged (q 9000) (row 3).R (row 3).m (q (row 3).last) (band (row 3).idx) (bounds 0 2000).left.left (road (row 3).tagged).left.left :=
  Tiled.bisY patch_3_9_left_left_left_left_left patch_3_9_left_left_left_left_right

private theorem patch_3_9_left_left_left : Tiled (row 3).tagged (q 9000) (row 3).R (row 3).m (q (row 3).last) (band (row 3).idx) (bounds 0 2000).left.left (road (row 3).tagged).left :=
  Tiled.bisT patch_3_9_left_left_left_left patch_3_9_left_left_left_right

private theorem patch_3_9_left_left : Tiled (row 3).tagged (q 9000) (row 3).R (row 3).m (q (row 3).last) (band (row 3).idx) (bounds 0 2000).left (road (row 3).tagged).left :=
  Tiled.bisY patch_3_9_left_left_left patch_3_9_left_left_right

private theorem patch_3_9_left : Tiled (row 3).tagged (q 9000) (row 3).R (row 3).m (q (row 3).last) (band (row 3).idx) (bounds 0 2000).left (road (row 3).tagged) :=
  Tiled.bisT patch_3_9_left_left patch_3_9_left_right

private theorem patch_3_9 : Tiled (row 3).tagged (q 9000) (row 3).R (row 3).m (q (row 3).last) (band (row 3).idx) (bounds 0 2000) (road (row 3).tagged) :=
  Tiled.bisY patch_3_9_left patch_3_9_right

private theorem patch_4_9_left_left : Tiled (row 4).tagged (q 9000) (row 4).R (row 4).m (q (row 4).last) (band (row 4).idx) (bounds 0 2000).left (road (row 4).tagged).left :=
  Tiled.bisY patch_4_9_left_left_left patch_4_9_left_left_right

private theorem patch_4_9_left : Tiled (row 4).tagged (q 9000) (row 4).R (row 4).m (q (row 4).last) (band (row 4).idx) (bounds 0 2000).left (road (row 4).tagged) :=
  Tiled.bisT patch_4_9_left_left patch_4_9_left_right

private theorem patch_4_9 : Tiled (row 4).tagged (q 9000) (row 4).R (row 4).m (q (row 4).last) (band (row 4).idx) (bounds 0 2000) (road (row 4).tagged) :=
  Tiled.bisY patch_4_9_left patch_4_9_right

private theorem patch_5_9_left_left_right : Tiled (row 5).tagged (q 9000) (row 5).R (row 5).m (q (row 5).last) (band (row 5).idx) (bounds 0 2000).left.right (road (row 5).tagged).left :=
  Tiled.bisT patch_5_9_left_left_right_left patch_5_9_left_left_right_right

private theorem patch_5_9_left_left : Tiled (row 5).tagged (q 9000) (row 5).R (row 5).m (q (row 5).last) (band (row 5).idx) (bounds 0 2000).left (road (row 5).tagged).left :=
  Tiled.bisY patch_5_9_left_left_left patch_5_9_left_left_right

private theorem patch_5_9_left : Tiled (row 5).tagged (q 9000) (row 5).R (row 5).m (q (row 5).last) (band (row 5).idx) (bounds 0 2000).left (road (row 5).tagged) :=
  Tiled.bisT patch_5_9_left_left patch_5_9_left_right

private theorem patch_5_9 : Tiled (row 5).tagged (q 9000) (row 5).R (row 5).m (q (row 5).last) (band (row 5).idx) (bounds 0 2000) (road (row 5).tagged) :=
  Tiled.bisY patch_5_9_left patch_5_9_right

private theorem patch_6_9_left_left_right_right : Tiled (row 6).tagged (q 9000) (row 6).R (row 6).m (q (row 6).last) (band (row 6).idx) (bounds 0 2000).left.right (road (row 6).tagged).left.right :=
  Tiled.bisY patch_6_9_left_left_right_right_left patch_6_9_left_left_right_right_right

private theorem patch_6_9_left_left_right : Tiled (row 6).tagged (q 9000) (row 6).R (row 6).m (q (row 6).last) (band (row 6).idx) (bounds 0 2000).left.right (road (row 6).tagged).left :=
  Tiled.bisT patch_6_9_left_left_right_left patch_6_9_left_left_right_right

private theorem patch_6_9_left_left : Tiled (row 6).tagged (q 9000) (row 6).R (row 6).m (q (row 6).last) (band (row 6).idx) (bounds 0 2000).left (road (row 6).tagged).left :=
  Tiled.bisY patch_6_9_left_left_left patch_6_9_left_left_right

private theorem patch_6_9_left : Tiled (row 6).tagged (q 9000) (row 6).R (row 6).m (q (row 6).last) (band (row 6).idx) (bounds 0 2000).left (road (row 6).tagged) :=
  Tiled.bisT patch_6_9_left_left patch_6_9_left_right

private theorem patch_6_9 : Tiled (row 6).tagged (q 9000) (row 6).R (row 6).m (q (row 6).last) (band (row 6).idx) (bounds 0 2000) (road (row 6).tagged) :=
  Tiled.bisY patch_6_9_left patch_6_9_right

theorem safe_row (i : ℕ) : (row i).Safe := by
  rcases i with _|i
  · exact ⟨patch_0_0,patch_0_9⟩
  rcases i with _|i
  · exact ⟨patch_1_0,patch_1_9⟩
  rcases i with _|i
  · exact ⟨patch_2_0,patch_2_9⟩
  rcases i with _|i
  · exact ⟨patch_3_0,patch_3_9⟩
  rcases i with _|i
  · exact ⟨patch_4_0,patch_4_9⟩
  rcases i with _|i
  · exact ⟨patch_5_0,patch_5_9⟩
  rcases i with _|i
  · exact ⟨patch_6_0,patch_6_9⟩
  rcases i with _|i
  · exact ⟨patch_7_0,patch_7_9⟩
  rcases i with _|i
  · exact ⟨patch_8_0,patch_8_9⟩
  rcases i with _|i
  · exact ⟨patch_9_0,patch_9_9⟩
  rcases i with _|i
  · exact ⟨patch_10_0,patch_10_9⟩
  rcases i with _|i
  · exact ⟨patch_11_0,patch_11_9⟩
  rcases i with _|i
  · exact ⟨patch_12_0,patch_12_9⟩
  rcases i with _|i
  · exact ⟨patch_13_0,patch_13_9⟩
  rcases i with _|i
  · exact ⟨patch_14_0,patch_14_9⟩
  rcases i with _|i
  · exact ⟨patch_15_0,patch_15_9⟩
  rcases i with _|i
  · exact ⟨patch_16_0,patch_16_9⟩
  rcases i with _|i
  · exact ⟨patch_17_0,patch_17_9⟩
  rcases i with _|i
  · exact ⟨patch_18_0,patch_18_9⟩
  rcases i with _|i
  · exact ⟨patch_19_0,patch_19_9⟩
  rcases i with _|i
  · exact ⟨patch_20_0,patch_20_9⟩
  exact ⟨patch_21_0,patch_21_9⟩
end JointEntropy.Hex.Eval.Check
