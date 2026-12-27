import JointEntropy.MidLines
import JointEntropy.MidNodes
import JointEntropy.MidNormalShort

open Set Teichmuller
namespace JointEntropy

/-- Certify a compatible exponent and coefficient for every dimension,
including the unbounded final range. The upper and lower endpoints of a
range play different roles. -/
theorem mid_groups {r : ℕ} (hr : 9 ≤ r) :
    ∃ P k : ℝ, R (r+2) ≤ P ∧ P ∈ Icc (5:ℝ) 6.07 ∧ k ∈ Icc (0:ℝ) (1/r) ∧
       MidNodes P midD ∧ MidNodes P (midQ k) := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  by_cases h9 : r ≤ 9
  · exact ⟨6.07, 1/9, (mid_upper_9 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h9)⟩, mid_nodes_607⟩
  by_cases h10 : r ≤ 10
  · exact ⟨5.95, 1/10, (mid_upper_10 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h10)⟩, mid_nodes_595⟩
  by_cases h12 : r ≤ 12
  · exact ⟨5.86, 1/12, (mid_upper_11 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h12)⟩, mid_nodes_586⟩
  by_cases h14 : r ≤ 14
  · exact ⟨5.73, 1/14, (mid_upper_13 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h14)⟩, mid_nodes_573⟩
  by_cases h17 : r ≤ 17
  · exact ⟨5.63, 1/17, (mid_upper_15 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h17)⟩, mid_nodes_563⟩
  by_cases h22 : r ≤ 22
  · exact ⟨5.53, 1/22, (mid_upper_18 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h22)⟩, mid_nodes_553⟩
  by_cases h31 : r ≤ 31
  · exact ⟨5.43, 1/31, (mid_upper_23 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h31)⟩, mid_nodes_543⟩
  by_cases h51 : r ≤ 51
  · exact ⟨5.33, 1/51, (mid_upper_32 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h51)⟩, mid_nodes_533⟩
  by_cases h120 : r ≤ 120
  · exact ⟨5.23, 1/120, (mid_upper_52 (n := r+2) (by omega)).le, by norm_num,
      ⟨by norm_num, one_div_le_one_div_of_le hr0 (by exact_mod_cast h120)⟩, mid_nodes_523⟩
  exact ⟨5.15, 0, (mid_upper_121 (n := r+2) (by omega)).le, by norm_num,
    ⟨le_rfl, by positivity⟩, mid_nodes_515⟩

end JointEntropy
