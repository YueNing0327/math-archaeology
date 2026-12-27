import JointEntropy.PentCreditMomentPart0
import JointEntropy.PentCreditMomentPart1
import JointEntropy.PentCreditMomentPart2
import JointEntropy.PentCreditMomentPart3
import JointEntropy.PentCreditMomentPart4
import JointEntropy.PentCreditMomentPart5
import JointEntropy.PentCreditMomentPart6
import JointEntropy.PentCreditMomentPart7
import JointEntropy.PentCreditMomentPart8
namespace JointEntropy.PentCredit
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
theorem massCheck : Checked .mass 0 1000000000000 1041055726319 1042338787489 := by
  have h := (Checked.join (Checked.join (Checked.join (Checked.join mass0 mass1) (Checked.join mass2 mass3)) (Checked.join (Checked.join mass4 mass5) (Checked.join mass6 mass7))) (Checked.join (Checked.join (Checked.join mass8 mass9) (Checked.join mass10 mass11)) (Checked.join (Checked.join mass12 mass13) (Checked.join mass14 mass15))))
  exact h
theorem shareCheck : Checked .share 0 1000000000000 1018439464135 1019199841027 := by
  have h := (Checked.join (Checked.join (Checked.join (Checked.join share0 share1) (Checked.join share2 share3)) (Checked.join (Checked.join share4 share5) (Checked.join share6 share7))) (Checked.join (Checked.join (Checked.join share8 share9) (Checked.join share10 share11)) (Checked.join (Checked.join share12 share13) (Checked.join share14 share15))))
  exact h
theorem squareCheck : Checked .square 0 1500000000000 538126403675 551237100921 := by
  have h := (Checked.join square0 square1)
  exact h
end JointEntropy.PentCredit
