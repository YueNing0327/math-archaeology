import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand3File00
import JointEntropy.PentZeroBand3File01

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band3 : Certified ⟨1,55000000000,1000000000000,0⟩ ⟨200000000000,400000000000,0,1000000000000⟩ := by
  apply Certified.up 500000000000 (by decide)
  apply Certified.up 250000000000 (by decide)
  apply Certified.up 125000000000 (by decide)
  apply Certified.up 62500000000 (by decide)
  apply Certified.left 300000000000
  exact ⟨part3_000, part3_000_ok, by decide +kernel⟩
  exact ⟨part3_001, part3_001_ok, by decide +kernel⟩
  apply Certified.left 300000000000
  apply Certified.up 93750000000 (by decide)
  exact ⟨part3_002, part3_002_ok, by decide +kernel⟩
  apply Certified.left 250000000000
  exact ⟨part3_003, part3_003_ok, by decide +kernel⟩
  exact ⟨part3_004, part3_004_ok, by decide +kernel⟩
  exact ⟨part3_005, part3_005_ok, by decide +kernel⟩
  apply Certified.up 187500000000 (by decide)
  apply Certified.left 300000000000
  apply Certified.up 156250000000 (by decide)
  apply Certified.left 250000000000
  exact ⟨part3_006, part3_006_ok, by decide +kernel⟩
  exact ⟨part3_007, part3_007_ok, by decide +kernel⟩
  exact ⟨part3_008, part3_008_ok, by decide +kernel⟩
  exact ⟨part3_009, part3_009_ok, by decide +kernel⟩
  exact ⟨part3_010, part3_010_ok, by decide +kernel⟩
  exact ⟨part3_011, part3_011_ok, by decide +kernel⟩
  exact ⟨part3_012, part3_012_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
