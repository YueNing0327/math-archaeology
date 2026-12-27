import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand7File00
import JointEntropy.PentZeroBand7File01
import JointEntropy.PentZeroBand7File02
import JointEntropy.PentZeroBand7File03
import JointEntropy.PentZeroBand7File04

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band7 : Certified ⟨3,29200000000,730000000000,0⟩ ⟨730000000000,1000000000000,1000000000,1000000000000⟩ := by
  apply Certified.up 500500000000 (by decide)
  apply Certified.up 250750000000 (by decide)
  apply Certified.up 125875000000 (by decide)
  apply Certified.left 865000000000
  apply Certified.up 63437500000 (by decide)
  apply Certified.left 797500000000
  apply Certified.up 32218750000 (by decide)
  apply Certified.left 763750000000
  apply Certified.up 16609375000 (by decide)
  exact ⟨part7_000, part7_000_ok, by decide +kernel⟩
  exact ⟨part7_001, part7_001_ok, by decide +kernel⟩
  apply Certified.up 16609375000 (by decide)
  exact ⟨part7_002, part7_002_ok, by decide +kernel⟩
  exact ⟨part7_003, part7_003_ok, by decide +kernel⟩
  apply Certified.left 763750000000
  apply Certified.up 47828125000 (by decide)
  apply Certified.left 746875000000
  exact ⟨part7_004, part7_004_ok, by decide +kernel⟩
  exact ⟨part7_005, part7_005_ok, by decide +kernel⟩
  exact ⟨part7_006, part7_006_ok, by decide +kernel⟩
  exact ⟨part7_007, part7_007_ok, by decide +kernel⟩
  apply Certified.up 32218750000 (by decide)
  apply Certified.left 831250000000
  apply Certified.up 16609375000 (by decide)
  exact ⟨part7_008, part7_008_ok, by decide +kernel⟩
  exact ⟨part7_009, part7_009_ok, by decide +kernel⟩
  apply Certified.up 16609375000 (by decide)
  exact ⟨part7_010, part7_010_ok, by decide +kernel⟩
  exact ⟨part7_011, part7_011_ok, by decide +kernel⟩
  exact ⟨part7_012, part7_012_ok, by decide +kernel⟩
  apply Certified.left 797500000000
  apply Certified.up 94656250000 (by decide)
  apply Certified.left 763750000000
  exact ⟨part7_013, part7_013_ok, by decide +kernel⟩
  exact ⟨part7_014, part7_014_ok, by decide +kernel⟩
  exact ⟨part7_015, part7_015_ok, by decide +kernel⟩
  exact ⟨part7_016, part7_016_ok, by decide +kernel⟩
  apply Certified.up 63437500000 (by decide)
  apply Certified.left 932500000000
  apply Certified.up 32218750000 (by decide)
  apply Certified.left 898750000000
  apply Certified.up 16609375000 (by decide)
  apply Certified.left 881875000000
  exact ⟨part7_017, part7_017_ok, by decide +kernel⟩
  exact ⟨part7_018, part7_018_ok, by decide +kernel⟩
  exact ⟨part7_019, part7_019_ok, by decide +kernel⟩
  apply Certified.up 16609375000 (by decide)
  apply Certified.left 915625000000
  exact ⟨part7_020, part7_020_ok, by decide +kernel⟩
  exact ⟨part7_021, part7_021_ok, by decide +kernel⟩
  exact ⟨part7_022, part7_022_ok, by decide +kernel⟩
  exact ⟨part7_023, part7_023_ok, by decide +kernel⟩
  apply Certified.up 32218750000 (by decide)
  apply Certified.left 966250000000
  apply Certified.up 16609375000 (by decide)
  apply Certified.left 949375000000
  exact ⟨part7_024, part7_024_ok, by decide +kernel⟩
  exact ⟨part7_025, part7_025_ok, by decide +kernel⟩
  exact ⟨part7_026, part7_026_ok, by decide +kernel⟩
  apply Certified.up 16609375000 (by decide)
  apply Certified.left 983125000000
  exact ⟨part7_027, part7_027_ok, by decide +kernel⟩
  exact ⟨part7_028, part7_028_ok, by decide +kernel⟩
  exact ⟨part7_029, part7_029_ok, by decide +kernel⟩
  exact ⟨part7_030, part7_030_ok, by decide +kernel⟩
  exact ⟨part7_031, part7_031_ok, by decide +kernel⟩
  exact ⟨part7_032, part7_032_ok, by decide +kernel⟩
  exact ⟨part7_033, part7_033_ok, by decide +kernel⟩
  exact ⟨part7_034, part7_034_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
