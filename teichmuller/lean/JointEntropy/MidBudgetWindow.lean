import JointEntropy.CellsEleven
import JointEntropy.CellsTen
import JointEntropy.MidBudget
import JointEntropy.TenRange

/-! The complete closed strips, without assumptions on the certificate. -/
namespace JointEntropy
open Set Cert

theorem mid_budget_eleven_range {p : ℝ} (hp : p ∈ Icc (5:ℝ) 6.07) :
    MidBudget 0.377 1.45 p := by
  have hm : (q 377).Holds 0.377 := by convert holds_q 377 using 1; norm_num
  have he : (q 1450).Holds 1.45 := by convert holds_q 1450 using 1; norm_num
  have hf : (q 1377).Holds (1+0.377) := by convert holds_q 1377 using 1; norm_num
  have hP : (bounds 5000 6070).Holds p := by
    apply bounds_holds
    constructor <;> norm_num <;> linarith only [hp.1, hp.2]
  exact mid_budget_of_cover hm he hf hP ⟨hp.1, by linarith only [hp.2]⟩
    (Or.inl ⟨rfl,rfl⟩) (Or.inl (by norm_num)) short_eleven_checked tall_eleven_checked

theorem mid_budget_ten {p : ℝ} (hp : p ∈ Icc (6.208:ℝ) 6.21) :
    MidBudget 0.431 1.38 p := by
  have hm : (q 431).Holds 0.431 := by convert holds_q 431 using 1; norm_num
  have he : (q 1380).Holds 1.38 := by convert holds_q 1380 using 1; norm_num
  have hf : (q 1431).Holds (1+0.431) := by convert holds_q 1431 using 1; norm_num
  have hP : (bounds 6208 6210).Holds p := by
    apply bounds_holds
    constructor <;> norm_num <;> linarith only [hp.1, hp.2]
  exact mid_budget_of_cover hm he hf hP ⟨by linarith only [hp.1], hp.2⟩
    (Or.inr ⟨rfl,rfl⟩) (Or.inr (by linarith only [hp.1])) short_ten_checked tall_ten_checked

/-- All integers at least eleven, with the actual rectangular endpoint. -/
theorem mid_budget_eleven {n : ℕ} (hn : 11 ≤ n) :
    MidBudget 0.377 1.45 (Teichmuller.R n) :=
  mid_budget_eleven_range (Ico_subset_Icc_self (Teichmuller.mid_range hn))

theorem mid_budget_ten_endpoint : MidBudget 0.431 1.38 (Teichmuller.R 10) :=
  mid_budget_ten Teichmuller.ten_range

end JointEntropy

