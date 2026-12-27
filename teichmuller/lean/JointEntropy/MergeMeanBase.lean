import JointEntropy.MergeDefs

/-! Power and root identities for folding a free coordinate into the
self-coordinate of a normalized row. -/

namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ}

theorem powerSum_continuous (hp : 1 < p) (c : Pt d) :
    Continuous (powerSum p c) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul
    ((continuous_apply j).abs.rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le))

theorem rootCost_continuous (hp : 1 < p) (c : Pt d) (t : ℝ) :
    Continuous (rootCost p c t) :=
  (continuous_const.add (powerSum_continuous hp c)).rpow_const fun _ =>
    Or.inr (div_nonneg zero_le_one (zero_lt_one.trans hp).le)

theorem disc_power_continuous {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c) :
    Continuous (fun u => disc p (powerSum p c u)) :=
  (continuous_const.add (powerSum_continuous hp c)).rpow_const fun u =>
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p hc u)).ne'

theorem qPart_continuous {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    Continuous (fun u => qPart p c u j) :=
  (continuous_const.mul ((continuous_apply j).abs.rpow_const
    (fun _ => Or.inr (zero_lt_one.trans hp).le))).mul (disc_power_continuous hp hc)

variable {c : Pt (d+1)}

theorem merged_nonneg (hc : 0 ≤ c) (i : Fin (d+1)) : 0 ≤ merged c i :=
  fun j => div_nonneg (hc (i.succAbove j)) (add_nonneg zero_le_one (hc i))

theorem powerSum_insert (p : ℝ) (c : Pt (d+1)) (i : Fin (d+1)) (u : Pt d) (t : ℝ) :
    powerSum p c (i.insertNth t u) = c i * |t|^p + ∑ j, c (i.succAbove j) * |u j|^p := by
  rw [powerSum, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

theorem powerSum_merged (p : ℝ) (hc : 0 ≤ c) (i : Fin (d+1)) (u : Pt d) :
    1 + powerSum p c (i.insertNth 1 u) = (1+c i)*(1+powerSum p (merged c i) u) := by
  have hi : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  rw [powerSum_insert, abs_one, Real.one_rpow, mul_one, ← add_assoc, mul_add, mul_one,
    powerSum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [merged, ← mul_assoc, mul_div_cancel₀ _ hi.ne']

theorem rootCost_merged (p : ℝ) (hc : 0 ≤ c) (i : Fin (d+1)) (u : Pt d) :
    rootCost p c 1 (i.insertNth 1 u) = boost p c i * rootCost p (merged c i) 1 u := by
  rw [rootCost, rootCost, Real.one_rpow, powerSum_merged p hc,
    Real.mul_rpow (add_nonneg zero_le_one (hc i))
      (add_nonneg zero_le_one (powerSum_nonneg p (merged_nonneg hc i) u))]
  rfl

end JointEntropy.Grid
