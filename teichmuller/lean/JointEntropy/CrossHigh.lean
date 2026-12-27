import JointEntropy.CrossSmall
import JointEntropy.CrossEstimate
import JointEntropy.CrossCheckCover
import JointEntropy.CellsCross

/-! Closed rectangular certificates imply the full real-variable bound
including the two small-parameter regimes and every interior d. -/
namespace JointEntropy.Cross
open JointEntropy.Cert Set

private theorem first {j : ℤ}
    (h : Covered (Check.test (q j) (q 1000) (q 680) (q 1000/q 16000) (q 500))
      (bounds 0 1000) (bounds 0 1000)) :
    Checked ((j:ℝ)/1000) 1 (1/16) (1/2) := by
  exact Check.checked (holds_q j) (by convert holds_q 1000 using 1; norm_num)
    (by convert holds_q 680 using 1; norm_num [cap])
    (by convert (holds_q 1000).div (holds_q 16000) using 1; norm_num)
    (by convert holds_q 500 using 1; norm_num) (by norm_num) h

private theorem second {j : ℤ}
    (h : Covered (Check.test (q j) (q 830) (q 710) (q 500) (q 710))
      (bounds 0 1000) (bounds 0 1000)) :
    Checked ((j:ℝ)/1000) 0.83 (1/2) 0.71 := by
  exact Check.checked (holds_q j) (by convert holds_q 830 using 1; norm_num)
    (by convert holds_q 710 using 1; norm_num [cap])
    (by convert holds_q 500 using 1; norm_num)
    (by convert holds_q 710 using 1; norm_num) (by norm_num) h

theorem high : High := by
  intro b s a d hb hs ha hd
  by_cases ht : b ≤ 1/16 ∨ s ≤ 1/64
  · exact small hb hs ha hd ht
  push Not at ht
  have hs' : s ∈ Icc (1/64:ℝ) 1 := ⟨ht.2.le,hs.2⟩
  have h (j : ℤ) (hj : j=0 ∨ j=1000)
      (h₀ : Checked ((j:ℝ)/1000) 1 (1/16) (1/2))
      (h₁ : Checked ((j:ℝ)/1000) 0.83 (1/2) 0.71) :
      bill (rate b) b s a (j/1000*b) ≤ 0.85*b := by
    have hj' : (j:ℝ)/1000=0 ∨ (j:ℝ)/1000=1 := by rcases hj with rfl|rfl <;> norm_num
    unfold rate
    split
    next hr => exact estimate h₀ hj' (.inl rfl) hb.1 ⟨ht.1.le,hr⟩ hs' ha
    next hr => exact estimate h₁ hj' (.inr rfl) hb.1 ⟨(lt_of_not_ge hr).le,hb.2⟩ hs' ha
  apply bill_ends hb hd
  · simpa using h 0 (.inl rfl) (first Check.high_0_0) (second Check.high_0_1)
  · have he := h 1000 (.inr rfl) (first Check.high_1_0) (second Check.high_1_1)
    rw [show ((1000:ℤ):ℝ)/1000*b = b by norm_num] at he
    exact he

end JointEntropy.Cross
