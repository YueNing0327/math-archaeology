import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand0File00
import JointEntropy.PentZeroBand0File01

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band0 : Certified ⟨0,35000000000,1000000000000,281602206268⟩ ⟨10000000000,200000000000,0,1000000000000⟩ := by
  apply Certified.up 500000000000 (by decide)
  apply Certified.up 250000000000 (by decide)
  apply Certified.up 125000000000 (by decide)
  apply Certified.up 62500000000 (by decide)
  exact ⟨part0_000, part0_000_ok, by decide +kernel⟩
  apply Certified.left 105000000000
  exact ⟨part0_001, part0_001_ok, by decide +kernel⟩
  apply Certified.up 93750000000 (by decide)
  exact ⟨part0_002, part0_002_ok, by decide +kernel⟩
  exact ⟨part0_003, part0_003_ok, by decide +kernel⟩
  apply Certified.up 187500000000 (by decide)
  apply Certified.left 105000000000
  exact ⟨part0_004, part0_004_ok, by decide +kernel⟩
  apply Certified.up 156250000000 (by decide)
  exact ⟨part0_005, part0_005_ok, by decide +kernel⟩
  exact ⟨part0_006, part0_006_ok, by decide +kernel⟩
  exact ⟨part0_007, part0_007_ok, by decide +kernel⟩
  exact ⟨part0_008, part0_008_ok, by decide +kernel⟩
  exact ⟨part0_009, part0_009_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
