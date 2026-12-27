import JointEntropy.StableDefs

/-! Strict positivity of the off-diagonal flows and their two-face
representation. These identities hold before imposing any balance or
choosing a minimizing box. The final cube can have dimension zero. -/

open MeasureTheory Set JointEntropy.Grid
namespace Teichmuller.Mix

variable {n d : ℕ} {p : ℝ}

private theorem strict_share {a : Table (d+1)} (ha : Positive a) (hp : 1 < p)
    (i : Fin (d+1)) (j : Fin d) : 0 < qMean p (relative a i) j := by
  have hc := relative_nonneg ha i
  have hj : 0 < relative a i j := div_pos (ha _ _) (ha _ _)
  have hpos (x : Pt d) (hx : x ∈ unit d) : 0 < qPart p (relative a i) x j := by
    have hu : 0 < x j := (hx j (mem_univ _)).1
    have hZ := add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p hc x)
    exact mul_pos (mul_pos hj (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne') _))
      (Real.rpow_pos_of_pos hZ _)
  unfold qMean
  have hnn : 0 ≤ᵐ[volume.restrict (unit d)] fun x => qPart p (relative a i) x j :=
    (ae_restrict_mem (unit_measurable d)).mono (fun x hx => (hpos x hx).le)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (qPart_integrable hp hc j),
    inter_eq_self_of_subset_right (fun x hx => (hpos x hx).ne'), unit_volume]
  exact zero_lt_one

/-- Positivity is strict for every distinct pair, including dimension two. -/
theorem marginal_pos {a : Table n} (ha : Positive a) (hp : 1 < p)
    {i j : Fin n} (hij : i ≠ j) : 0 < marginal a p i j := by
  cases n with
  | zero => exact i.elim0
  | succ d =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    rw [marginal_eq ha hp]
    exact mul_pos (Real.rpow_pos_of_pos (ha _ _) _) (strict_share ha hp i k)

private theorem face_root {a : Table (d+1)} (ha : Positive a) (p : ℝ)
    (i : Fin (d+1)) (u : Pt d) :
    weight a p i (i.insertNth 1 u) = (a i i)^(1/p) * rootCost p (relative a i) 1 u := by
  have h := Real.rpow_nonneg (zero_le_one : (0:ℝ) ≤ 1) p
  rw [weight, rootCost, ← Real.mul_rpow (ha _ _).le
    (add_nonneg h (powerSum_nonneg p (relative_nonneg ha i) u))]
  apply congrArg (fun z : ℝ => z^(1/p))
  rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, abs_one, mul_add,
    powerSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fin.insertNth_apply_succAbove, relative, ← mul_assoc, mul_div_cancel₀ _ (ha _ _).ne']

private theorem row_root {a : Table (d+1)} (ha : Positive a) (hp : 1 < p)
    (i : Fin (d+1)) :
    rowMean a p i = (a i i)^(1/p) * ∫ u in unit d, rootCost p (relative a i) 1 u := by
  rw [rowMean_eq ha hp.le, edgeMean_eq ha hp, Fin.sum_univ_succAbove _ i,
    rootMean_euler hp (relative_nonneg ha i), mul_add, Finset.mul_sum]
  have hd : marginal a p i i = 0 := by simp [marginal]
  simp_rw [hd, zero_add, marginal_eq ha hp]

theorem rowMean_face {a : Table (d+1)} (ha : Positive a) (hp : 1 < p)
    (i : Fin (d+1)) :
    rowMean a p i = ∫ u in unit d, weight a p i (i.insertNth 1 u) := by
  simp_rw [face_root ha p i, integral_const_mul, row_root ha hp]

/-- Integrating along the j-th free coordinate gives the mean on the
double face minus the original mean. Both faces have unit mass. -/
theorem marginal_face {a : Table (d+2)} (ha : Positive a) (hp : 1 < p)
    (i : Fin (d+2)) (j : Fin (d+1)) :
    marginal a p i (i.succAbove j) =
      (∫ u in unit d, weight a p i (i.insertNth 1 (j.insertNth 1 u))) - rowMean a p i := by
  have hc := relative_nonneg ha i
  simp_rw [face_root ha p i, rootCost_merged p hc j, integral_const_mul,
    merge_rootMean hp hc j, marginal_eq ha hp i j, row_root ha hp i]
  ring

end Teichmuller.Mix
