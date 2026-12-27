import JointEntropy.PentZeroApply
import JointEntropy.PentZeroBand6File00

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

theorem band6 : Certified ⟨2,80000000000,1000000000000,0⟩ ⟨1000000000000,1000000000000,1000000000,1000000000000⟩ := by
  exact ⟨part6_000, part6_000_ok, by decide +kernel⟩

end JointEntropy.Grid.PentProjection.Zero
