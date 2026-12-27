import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand4File00
import JointEntropy.PentZeroBand4File01

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band4 : Certified ⟨1,80000000000,1000000000000,0⟩ ⟨400000000000,700000000000,0,1000000000000⟩ := by
  apply Certified.up 500000000000 (by decide)
  apply Certified.up 250000000000 (by decide)
  apply Certified.up 125000000000 (by decide)
  apply Certified.left 550000000000
  apply Certified.up 62500000000 (by decide)
  apply Certified.left 475000000000
  exact ⟨part4_000, part4_000_ok, by decide +kernel⟩
  exact ⟨part4_001, part4_001_ok, by decide +kernel⟩
  exact ⟨part4_002, part4_002_ok, by decide +kernel⟩
  apply Certified.up 62500000000 (by decide)
  apply Certified.left 625000000000
  exact ⟨part4_003, part4_003_ok, by decide +kernel⟩
  exact ⟨part4_004, part4_004_ok, by decide +kernel⟩
  exact ⟨part4_005, part4_005_ok, by decide +kernel⟩
  exact ⟨part4_006, part4_006_ok, by decide +kernel⟩
  exact ⟨part4_007, part4_007_ok, by decide +kernel⟩
  exact ⟨part4_008, part4_008_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
