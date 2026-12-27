import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand2File00
import JointEntropy.PentZeroBand2File01
import JointEntropy.PentZeroBand2File02
import JointEntropy.PentZeroBand2File03
import JointEntropy.PentZeroBand2File04
import JointEntropy.PentZeroBand2File05
import JointEntropy.PentZeroBand2File06
import JointEntropy.PentZeroBand2File07
import JointEntropy.PentZeroBand2File08
import JointEntropy.PentZeroBand2File09
import JointEntropy.PentZeroBand2File10
import JointEntropy.PentZeroBand2File11
import JointEntropy.PentZeroBand2File12

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band2 : Certified ⟨1,35000000000,1000000000000,0⟩ ⟨10000000000,200000000000,0,1000000000000⟩ := by
  apply Certified.up 500000000000 (by decide)
  apply Certified.up 250000000000 (by decide)
  apply Certified.up 125000000000 (by decide)
  apply Certified.up 62500000000 (by decide)
  apply Certified.left 105000000000
  apply Certified.up 31250000000 (by decide)
  exact ⟨part2_000, part2_000_ok, by decide +kernel⟩
  exact ⟨part2_001, part2_001_ok, by decide +kernel⟩
  exact ⟨part2_002, part2_002_ok, by decide +kernel⟩
  apply Certified.left 105000000000
  apply Certified.up 93750000000 (by decide)
  apply Certified.left 57500000000
  exact ⟨part2_003, part2_003_ok, by decide +kernel⟩
  apply Certified.up 78125000000 (by decide)
  exact ⟨part2_004, part2_004_ok, by decide +kernel⟩
  exact ⟨part2_005, part2_005_ok, by decide +kernel⟩
  exact ⟨part2_006, part2_006_ok, by decide +kernel⟩
  apply Certified.up 93750000000 (by decide)
  apply Certified.left 152500000000
  apply Certified.up 78125000000 (by decide)
  exact ⟨part2_007, part2_007_ok, by decide +kernel⟩
  apply Certified.left 128750000000
  apply Certified.up 85937500000 (by decide)
  exact ⟨part2_008, part2_008_ok, by decide +kernel⟩
  apply Certified.left 116875000000
  exact ⟨part2_009, part2_009_ok, by decide +kernel⟩
  apply Certified.up 89843750000 (by decide)
  exact ⟨part2_010, part2_010_ok, by decide +kernel⟩
  exact ⟨part2_011, part2_011_ok, by decide +kernel⟩
  apply Certified.up 85937500000 (by decide)
  exact ⟨part2_012, part2_012_ok, by decide +kernel⟩
  apply Certified.left 140625000000
  apply Certified.up 89843750000 (by decide)
  exact ⟨part2_013, part2_013_ok, by decide +kernel⟩
  exact ⟨part2_014, part2_014_ok, by decide +kernel⟩
  exact ⟨part2_015, part2_015_ok, by decide +kernel⟩
  exact ⟨part2_016, part2_016_ok, by decide +kernel⟩
  apply Certified.left 152500000000
  apply Certified.up 109375000000 (by decide)
  apply Certified.left 128750000000
  apply Certified.up 101562500000 (by decide)
  apply Certified.left 116875000000
  exact ⟨part2_017, part2_017_ok, by decide +kernel⟩
  apply Certified.up 97656250000 (by decide)
  exact ⟨part2_018, part2_018_ok, by decide +kernel⟩
  exact ⟨part2_019, part2_019_ok, by decide +kernel⟩
  apply Certified.left 116875000000
  exact ⟨part2_020, part2_020_ok, by decide +kernel⟩
  apply Certified.up 105468750000 (by decide)
  exact ⟨part2_021, part2_021_ok, by decide +kernel⟩
  exact ⟨part2_022, part2_022_ok, by decide +kernel⟩
  apply Certified.up 101562500000 (by decide)
  apply Certified.left 140625000000
  apply Certified.up 97656250000 (by decide)
  apply Certified.left 134687500000
  exact ⟨part2_023, part2_023_ok, by decide +kernel⟩
  exact ⟨part2_024, part2_024_ok, by decide +kernel⟩
  apply Certified.left 134687500000
  exact ⟨part2_025, part2_025_ok, by decide +kernel⟩
  apply Certified.up 99609375000 (by decide)
  exact ⟨part2_026, part2_026_ok, by decide +kernel⟩
  exact ⟨part2_027, part2_027_ok, by decide +kernel⟩
  apply Certified.up 97656250000 (by decide)
  exact ⟨part2_028, part2_028_ok, by decide +kernel⟩
  apply Certified.left 146562500000
  exact ⟨part2_029, part2_029_ok, by decide +kernel⟩
  exact ⟨part2_030, part2_030_ok, by decide +kernel⟩
  apply Certified.left 140625000000
  apply Certified.up 105468750000 (by decide)
  apply Certified.left 134687500000
  exact ⟨part2_031, part2_031_ok, by decide +kernel⟩
  apply Certified.up 103515625000 (by decide)
  exact ⟨part2_032, part2_032_ok, by decide +kernel⟩
  exact ⟨part2_033, part2_033_ok, by decide +kernel⟩
  apply Certified.left 134687500000
  exact ⟨part2_034, part2_034_ok, by decide +kernel⟩
  apply Certified.up 107421875000 (by decide)
  exact ⟨part2_035, part2_035_ok, by decide +kernel⟩
  exact ⟨part2_036, part2_036_ok, by decide +kernel⟩
  apply Certified.up 105468750000 (by decide)
  apply Certified.left 146562500000
  apply Certified.up 103515625000 (by decide)
  exact ⟨part2_037, part2_037_ok, by decide +kernel⟩
  apply Certified.left 143593750000
  exact ⟨part2_038, part2_038_ok, by decide +kernel⟩
  exact ⟨part2_039, part2_039_ok, by decide +kernel⟩
  exact ⟨part2_040, part2_040_ok, by decide +kernel⟩
  apply Certified.left 146562500000
  apply Certified.up 107421875000 (by decide)
  apply Certified.left 143593750000
  exact ⟨part2_041, part2_041_ok, by decide +kernel⟩
  exact ⟨part2_042, part2_042_ok, by decide +kernel⟩
  apply Certified.left 143593750000
  exact ⟨part2_043, part2_043_ok, by decide +kernel⟩
  exact ⟨part2_044, part2_044_ok, by decide +kernel⟩
  apply Certified.up 107421875000 (by decide)
  exact ⟨part2_045, part2_045_ok, by decide +kernel⟩
  exact ⟨part2_046, part2_046_ok, by decide +kernel⟩
  apply Certified.left 128750000000
  exact ⟨part2_047, part2_047_ok, by decide +kernel⟩
  apply Certified.up 117187500000 (by decide)
  apply Certified.left 140625000000
  apply Certified.up 113281250000 (by decide)
  apply Certified.left 134687500000
  exact ⟨part2_048, part2_048_ok, by decide +kernel⟩
  apply Certified.up 111328125000 (by decide)
  exact ⟨part2_049, part2_049_ok, by decide +kernel⟩
  exact ⟨part2_050, part2_050_ok, by decide +kernel⟩
  exact ⟨part2_051, part2_051_ok, by decide +kernel⟩
  apply Certified.up 113281250000 (by decide)
  apply Certified.left 146562500000
  apply Certified.up 111328125000 (by decide)
  apply Certified.left 143593750000
  exact ⟨part2_052, part2_052_ok, by decide +kernel⟩
  exact ⟨part2_053, part2_053_ok, by decide +kernel⟩
  exact ⟨part2_054, part2_054_ok, by decide +kernel⟩
  apply Certified.up 111328125000 (by decide)
  apply Certified.left 149531250000
  exact ⟨part2_055, part2_055_ok, by decide +kernel⟩
  exact ⟨part2_056, part2_056_ok, by decide +kernel⟩
  apply Certified.left 149531250000
  exact ⟨part2_057, part2_057_ok, by decide +kernel⟩
  exact ⟨part2_058, part2_058_ok, by decide +kernel⟩
  apply Certified.left 146562500000
  apply Certified.up 115234375000 (by decide)
  exact ⟨part2_059, part2_059_ok, by decide +kernel⟩
  exact ⟨part2_060, part2_060_ok, by decide +kernel⟩
  apply Certified.up 115234375000 (by decide)
  apply Certified.left 149531250000
  exact ⟨part2_061, part2_061_ok, by decide +kernel⟩
  exact ⟨part2_062, part2_062_ok, by decide +kernel⟩
  exact ⟨part2_063, part2_063_ok, by decide +kernel⟩
  apply Certified.left 140625000000
  exact ⟨part2_064, part2_064_ok, by decide +kernel⟩
  apply Certified.up 121093750000 (by decide)
  apply Certified.left 146562500000
  exact ⟨part2_065, part2_065_ok, by decide +kernel⟩
  exact ⟨part2_066, part2_066_ok, by decide +kernel⟩
  exact ⟨part2_067, part2_067_ok, by decide +kernel⟩
  apply Certified.up 109375000000 (by decide)
  apply Certified.left 176250000000
  apply Certified.up 101562500000 (by decide)
  exact ⟨part2_068, part2_068_ok, by decide +kernel⟩
  apply Certified.left 164375000000
  apply Certified.up 105468750000 (by decide)
  exact ⟨part2_069, part2_069_ok, by decide +kernel⟩
  exact ⟨part2_070, part2_070_ok, by decide +kernel⟩
  exact ⟨part2_071, part2_071_ok, by decide +kernel⟩
  exact ⟨part2_072, part2_072_ok, by decide +kernel⟩
  apply Certified.left 176250000000
  apply Certified.up 117187500000 (by decide)
  apply Certified.left 164375000000
  apply Certified.up 113281250000 (by decide)
  apply Certified.left 158437500000
  apply Certified.up 111328125000 (by decide)
  exact ⟨part2_073, part2_073_ok, by decide +kernel⟩
  exact ⟨part2_074, part2_074_ok, by decide +kernel⟩
  exact ⟨part2_075, part2_075_ok, by decide +kernel⟩
  apply Certified.left 158437500000
  apply Certified.up 115234375000 (by decide)
  exact ⟨part2_076, part2_076_ok, by decide +kernel⟩
  exact ⟨part2_077, part2_077_ok, by decide +kernel⟩
  exact ⟨part2_078, part2_078_ok, by decide +kernel⟩
  exact ⟨part2_079, part2_079_ok, by decide +kernel⟩
  apply Certified.left 164375000000
  apply Certified.up 121093750000 (by decide)
  apply Certified.left 158437500000
  apply Certified.up 119140625000 (by decide)
  exact ⟨part2_080, part2_080_ok, by decide +kernel⟩
  exact ⟨part2_081, part2_081_ok, by decide +kernel⟩
  exact ⟨part2_082, part2_082_ok, by decide +kernel⟩
  apply Certified.left 158437500000
  exact ⟨part2_083, part2_083_ok, by decide +kernel⟩
  exact ⟨part2_084, part2_084_ok, by decide +kernel⟩
  exact ⟨part2_085, part2_085_ok, by decide +kernel⟩
  exact ⟨part2_086, part2_086_ok, by decide +kernel⟩
  apply Certified.up 187500000000 (by decide)
  apply Certified.left 105000000000
  exact ⟨part2_087, part2_087_ok, by decide +kernel⟩
  apply Certified.up 156250000000 (by decide)
  apply Certified.left 152500000000
  apply Certified.up 140625000000 (by decide)
  apply Certified.left 128750000000
  exact ⟨part2_088, part2_088_ok, by decide +kernel⟩
  apply Certified.up 132812500000 (by decide)
  exact ⟨part2_089, part2_089_ok, by decide +kernel⟩
  exact ⟨part2_090, part2_090_ok, by decide +kernel⟩
  exact ⟨part2_091, part2_091_ok, by decide +kernel⟩
  apply Certified.up 140625000000 (by decide)
  apply Certified.left 176250000000
  apply Certified.up 132812500000 (by decide)
  apply Certified.left 164375000000
  exact ⟨part2_092, part2_092_ok, by decide +kernel⟩
  exact ⟨part2_093, part2_093_ok, by decide +kernel⟩
  exact ⟨part2_094, part2_094_ok, by decide +kernel⟩
  exact ⟨part2_095, part2_095_ok, by decide +kernel⟩
  exact ⟨part2_096, part2_096_ok, by decide +kernel⟩
  exact ⟨part2_097, part2_097_ok, by decide +kernel⟩
  exact ⟨part2_098, part2_098_ok, by decide +kernel⟩
  exact ⟨part2_099, part2_099_ok, by decide +kernel⟩
  exact ⟨part2_100, part2_100_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
