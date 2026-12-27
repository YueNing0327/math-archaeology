import JointEntropy.PentCreditTail
import JointEntropy.PentCreditRoots

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

variable {h w q j u γ β B : ℝ}
private theorem p0 : (pt 0).Holds (0 : ℝ) := by convert pt_ok 0 using 1; norm_num [val,D]
private theorem p80000 : (pt 8000000000000).Holds (8 : ℝ) := by convert pt_ok 8000000000000 using 1; norm_num [val,D]
private theorem p1 : (pt 100000000).Holds (0.0001 : ℝ) := by convert pt_ok 100000000 using 1; norm_num [val,D]
private theorem p100 : (pt 10000000000).Holds (0.01 : ℝ) := by convert pt_ok 10000000000 using 1; norm_num [val,D]
private theorem p1000 : (pt 100000000000).Holds (0.1 : ℝ) := by convert pt_ok 100000000000 using 1; norm_num [val,D]
private theorem p5300 : (pt 530000000000).Holds (0.53 : ℝ) := by convert pt_ok 530000000000 using 1; norm_num [val,D]
private theorem p10000 : (pt 1000000000000).Holds (1 : ℝ) := by convert pt_ok 1000000000000 using 1; norm_num [val,D]
theorem Envelope.assemble (e : Envelope h w q j u γ) (c : Choice u β B)
    (h0 : Covered root0) (h1 : Covered root1) (h2 : Covered root2) (h3 : Covered root3) (h4 : Covered root4) :
    Paid γ h w q j β B := by
  rcases le_total 8 w with hw|hw
  · exact e.large c hw
  rcases le_total h 0.0001 with hl|hl
  · exact e.tiny c hl
  rcases le_total h 0.01 with hu|hl0
  · exact h0.sound e c ⟨0.0001,0.01,0,8,p1,p100,p0,p80000,by norm_num,le_rfl,hl,
      fun _ => hu,e.wp.le,hw,fun he => False.elim ((e.small (by linarith only [hu])).not_ge he)⟩
  rcases le_total h 0.1 with hu|hl1
  · exact h1.sound e c ⟨0.01,0.1,0,8,p100,p1000,p0,p80000,by norm_num,le_rfl,hl0,
      fun _ => hu,e.wp.le,hw,fun he => False.elim ((e.small (by linarith only [hu])).not_ge he)⟩
  rcases le_total h 0.53 with hu|hl2
  · exact h2.sound e c ⟨0.1,0.53,0,8,p1000,p5300,p0,p80000,by norm_num,le_rfl,hl1,
      fun _ => hu,e.wp.le,hw,fun he => False.elim ((e.small (by linarith only [hu])).not_ge he)⟩
  rcases le_total h 1 with hu|hl3
  · exact h3.sound e c ⟨0.53,1,0,8,p5300,p10000,p0,p80000,by norm_num,le_rfl,hl2,
      fun _ => hu,e.wp.le,hw,fun _ => rfl⟩
  exact h4.sound e c ⟨1,1,0,8,p10000,p10000,p0,p80000,by norm_num,le_rfl,hl3,
      by intro he; contradiction,e.wp.le,hw,fun _ => rfl⟩
end JointEntropy.PentCredit
