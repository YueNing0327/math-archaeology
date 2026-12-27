import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand1File00

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band1 : Certified ⟨0,55000000000,1000000000000,382855716373⟩ ⟨200000000000,400000000000,0,1000000000000⟩ := by
  apply Certified.up 500000000000 (by decide)
  apply Certified.up 250000000000 (by decide)
  apply Certified.up 125000000000 (by decide)
  exact ⟨part1_000, part1_000_ok, by decide +kernel⟩
  apply Certified.up 187500000000 (by decide)
  apply Certified.left 300000000000
  exact ⟨part1_001, part1_001_ok, by decide +kernel⟩
  exact ⟨part1_002, part1_002_ok, by decide +kernel⟩
  exact ⟨part1_003, part1_003_ok, by decide +kernel⟩
  exact ⟨part1_004, part1_004_ok, by decide +kernel⟩
  exact ⟨part1_005, part1_005_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
