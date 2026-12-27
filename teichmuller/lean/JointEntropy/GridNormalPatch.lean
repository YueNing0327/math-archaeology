import JointEntropy.GridInvoiceDefs
import JointEntropy.GridNormalScore

/-! Pass from the exact finite extremal argument to the actual geometry
of an open-cell patch, with no approximation of the loss integrand. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid
variable {d m : ℕ} [NeZero m] {p : ℝ} {c : Pt d}

theorem sum_unit_cells (A : Set (Cell d m)) (k : Fin d) (F : Set ℝ → ℝ) :
    (m:ℝ)^d * (∫ u in unit d, F (fiber (region A) k u)) =
      ∑ x, F (strip (line A k x)) := by
  let h := fun u => F (fiber (region A) k u)
  have he (x : Cell d m) : h =ᵐ[volume.restrict (box x)] fun _ => F (strip (line A k x)) := by
    filter_upwards [ae_restrict_mem (box_measurable x)] with u hu
    exact congrArg F (region_line A k hu)
  have hi (x : Cell d m) : IntegrableOn h (box x) := by
    have hf : volume (box x) ≠ ⊤ :=
      measure_ne_top_of_subset (box_sub_unit x) (by rw [unit_volume]; simp)
    exact (integrableOn_const hf).congr (he x).symm
  have hdis : Pairwise (Disjoint on (box : Cell d m → Set (Pt d))) :=
    fun _ _ h => box_disjoint h
  change (m:ℝ)^d * (∫ u in unit d, h u) = _
  rw [← setIntegral_congr_set (box_cover d m), integral_iUnion_fintype box_measurable hdis hi,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [integral_congr_ae (he x), setIntegral_const, smul_eq_mul, box_volume, ← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero _ hm), one_mul]

omit [NeZero m] in
theorem surplus_avg (hp : 1 < p) (hc : 0 ≤ c) (x : Cell d m) :
    surplus p c x = avg x (fun y => gMean p c - disc p (powerSum p c y)) := by
  have he (y : Pt d) : gMean p c - disc p (powerSum p c y) =
      loss p c y - (1-gMean p c) := by unfold loss; ring
  have hi : IntegrableOn (fun u => loss p c (point x u)) (unit d) :=
    unit_integrable ((loss_continuous hp hc).comp (show Continuous (point x) by unfold point; fun_prop))
  simp_rw [surplus, avg, he]
  rw [integral_sub hi (unit_integrable continuous_const), setIntegral_const, measureReal_def,
    unit_volume, ENNReal.toReal_one, one_smul, loss_mean hp hc]

theorem normal_patch (hp : 1 < p) (hc : 0 ≤ c) (A : Set (Cell d m))
    {B : ℝ → ℝ}
    (hline : ∀ L : Set (Fin m), premium p L ≤ sectionPrice B (strip L)) :
    (∫ x in region A, gMean p c - disc p (powerSum p c x)) ≤
      ∑ k, qHat p c k * invoice B (region A) k := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hg : Continuous (fun x => gMean p c - disc p (powerSum p c x)) := by
    have h : (fun x => gMean p c - disc p (powerSum p c x)) =
        fun x => loss p c x - (1-gMean p c) := by funext x; unfold loss; ring
    rw [h]
    exact (loss_continuous hp hc).sub continuous_const
  apply le_of_mul_le_mul_left _ (pow_pos hm d)
  rw [← region_avg A hg, ← show surplus p c = (fun x : Cell d m =>
      avg x (fun y => gMean p c - disc p (powerSum p c y))) from funext (surplus_avg hp hc),
    Finset.mul_sum]
  refine (normal_score hp hc A).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_left_comm, invoice, sum_unit_cells]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => hline _) (qHat_bounds hp hc k).1

omit [NeZero m] in
theorem mid_line {r : ℕ} (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (Teichmuller.R (r+2)))
    (L : Set (Fin m)) : premium p L ≤ sectionPrice (midB r) (strip L) := by
  have h := mid_irregular hr hp (strip_measurable L) (strip_sub L)
  rw [sectionPrice, unitCost, mid_verticalCost_eq]
  simpa only [premium, sub_eq_neg_add, add_comm] using h

end JointEntropy.Grid

