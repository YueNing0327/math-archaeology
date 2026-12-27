import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand5File00
import JointEntropy.PentZeroBand5File01

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band5 : Certified ⟨1,80000000000,1000000000000,0⟩ ⟨700000000000,1000000000000,1000000000,1000000000000⟩ := by
  apply Certified.up 500500000000 (by decide)
  apply Certified.up 250750000000 (by decide)
  apply Certified.up 125875000000 (by decide)
  apply Certified.left 850000000000
  apply Certified.up 63437500000 (by decide)
  apply Certified.left 775000000000
  exact ⟨part5_000, part5_000_ok, by decide +kernel⟩
  apply Certified.up 32218750000 (by decide)
  exact ⟨part5_001, part5_001_ok, by decide +kernel⟩
  exact ⟨part5_002, part5_002_ok, by decide +kernel⟩
  exact ⟨part5_003, part5_003_ok, by decide +kernel⟩
  apply Certified.up 63437500000 (by decide)
  apply Certified.left 925000000000
  apply Certified.up 32218750000 (by decide)
  apply Certified.left 887500000000
  exact ⟨part5_004, part5_004_ok, by decide +kernel⟩
  exact ⟨part5_005, part5_005_ok, by decide +kernel⟩
  exact ⟨part5_006, part5_006_ok, by decide +kernel⟩
  apply Certified.up 32218750000 (by decide)
  apply Certified.left 962500000000
  exact ⟨part5_007, part5_007_ok, by decide +kernel⟩
  exact ⟨part5_008, part5_008_ok, by decide +kernel⟩
  exact ⟨part5_009, part5_009_ok, by decide +kernel⟩
  exact ⟨part5_010, part5_010_ok, by decide +kernel⟩
  exact ⟨part5_011, part5_011_ok, by decide +kernel⟩
  exact ⟨part5_012, part5_012_ok, by decide +kernel⟩
  exact ⟨part5_013, part5_013_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
