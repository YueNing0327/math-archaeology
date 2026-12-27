import JointEntropy.PentZeroDefs
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def part4_008 : Tree := (.cell 2390457218667 619667278325 478572592854 1493801582186 0)
theorem part4_008_ok : verify ⟨1,80000000000,1000000000000,0⟩ ⟨400000000000,700000000000,500000000000,1000000000000⟩ part4_008 = true := by decide +kernel

end JointEntropy.Grid.PentProjection.Zero
