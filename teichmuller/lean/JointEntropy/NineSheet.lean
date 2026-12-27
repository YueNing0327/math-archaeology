import JointEntropy.NineLarge
import JointEntropy.NineSmall
import JointEntropy.NineShare
import JointEntropy.NarrowSplit

noncomputable section
open Set
namespace JointEntropy.Nine
open Grid.Narrow (SheetTest CanPay Split D₀)
variable {q p : ℝ}

def split : Split := ⟨0.415,0.77,12.24,by norm_num,by norm_num,by norm_num⟩

theorem sheet_test (hq : admissible q) (hp : p ∈ Icc (6.409:ℝ) 6.410) :
    SheetTest split (tariff hq) p := by
  intro U I R L z hU hlen hS hUs hR hs hI hf hz
  refine ⟨?_,projection hU hlen hS hUs hR hs hI hq⟩
  have hd : D₀ split p z = D p z := by
    simp only [D₀, D, split, show (1:ℝ)-0.415 = 0.585 by norm_num]
  rw [hd]
  rcases le_total z 2.3 with h|h
  · exact small_plane hU hlen hS hUs hR hs hI hf hq hp ⟨hz,h⟩ rfl
  · exact large_plane hU hlen hS hUs hR hs hI hq hp h rfl

theorem can_pay (hp : p ∈ Icc (6.409:ℝ) 6.410) :
    CanPay p split.α split.A :=
  fun hY hv hl hg => endpoint_payment hp hY hv hl hg

end JointEntropy.Nine
