import JointEntropy.QuartReal

open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Quart
variable {m : ℕ} [NeZero m] {a : Table 4} {p : ℝ}

theorem settle (ha : Positive a) (hp : 1 < p) (hb : InBalance a p) (k : Fin 4)
    (A : Set (Cell 3 m)) {B : Table 3}
    (hB : Local B) (hw : ∀ i, ∑ j, Q a p k i j * B i j ≤ residual a p k A i)
    (hl : Links (price p A) (N p A) (pi₂ A) (pi₁ A)) :
    (∫ y in region A, (∑ i, rowMean a p i) - normalFee a p k y) ≤
      ∑ i, gridCost (tangentFee a p k i) i A := by
  let X := fun i => marginal a p k (axis k i)
  let Y := fun i => marginal a p (axis k i) k
  have hq (i j : Fin 3) (hne : i ≠ j) : 0 < Q a p k i j :=
    Mix.marginal_pos ha hp fun he => hne (Fin.succAbove_right_injective he)
  have hz (i : Fin 3) : Q a p k i i = 0 := by simp [Q,marginal]
  have he (i : Fin 3) : Y i + (∑ j, Q a p k i j) = X i + ∑ j, Q a p k j i := by
    have h := hb (axis k i)
    rw [Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove _ k] at h
    exact h
  have hx : (∑ i, X i) = ∑ i, Y i := by
    have h := hb k
    rw [Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove _ k] at h
    exact add_left_cancel h
  have h := route hq hz (fun _ => marginal_nonneg ha hp.le _ _)
    (fun _ => marginal_nonneg ha hp.le _ _) he hB hl hw (real_row ha hp k A)
  have cost := (normal ha hp k A).trans h
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hv : (m:ℝ)^2 * volume.real (region A) = V A := by
    rw [region_volume,V,seats_card]
    field_simp
  have hf : volume (region A) ≠ ⊤ := measure_ne_top_of_subset (region_sub A)
    (by rw [unit_volume];simp)
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  rw [integral_sub (integrableOn_const hf)
    ((unit_integrable (normalFee_continuous ha hp k)).mono_set (region_sub A)),
    setIntegral_const,smul_eq_mul,mul_sub,← mul_assoc,hv,
    Fin.sum_univ_succAbove (rowMean a p) k,rowMean_eq ha hp.le,
    Fin.sum_univ_succAbove (marginal a p k) k,
    show marginal a p k k = 0 by simp [marginal]]
  simp only [residual, X,Y,axis,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.sum_mul] at cost hx ⊢
  linarith only [cost,congrArg (fun z => V A*z) hx]

end JointEntropy.Grid.Quart
