import JointEntropy.CutSettlement
import JointEntropy.TenRate
import JointEntropy.DecNormal

/-!
# Physical normal invoice

The passage from normalized tests to signed box-face prices is independent
of the tariff. On grid patches integrability follows directly from the
finite range of the vector of corrected lengths; no bound on the bare
logarithm at an empty fiber is needed.
-/

open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Dec

variable {d : ℕ} {p r F : ℝ} {a : Table (d+1)} {B : ℝ → ℝ}

theorem normal_cuts_of_test (ha : Positive a) (hp : 1 < p)
    (hB : ∀ u, 0 ≤ B u) (htest : ∀ k : Fin (d+1), NormalTest p (relative a k) B) :
    NormalCuts a p F B := by
  intro k m _ A
  let S := region A
  let C := (a k k)^(1/p)
  let c := relative a k
  have hc := relative_nonneg ha k
  have hC : 0 ≤ C := Real.rpow_nonneg (ha k k).le _
  have hS : MeasurableSet S := region_measurable A
  have hs : S ⊆ unit d := region_sub A
  have hfi : volume S ≠ ⊤ := measure_ne_top_of_subset hs (by rw [unit_volume]; simp)
  have he : Integrable (fun _ => edgeMean a p k k) (volume.restrict S) :=
    integrableOn_const hfi
  have hn : Integrable (normalFee a p k) (volume.restrict S) :=
    (unit_integrable (normalFee_continuous ha hp k)).mono_set hs
  have hcost (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun x => marginal a p k (k.succAbove j) * unitCost B (fiber S j x))
        (volume.restrict S) := by
    have h := lengths_integrable A k (fun L =>
      -Real.log (L (k.succAbove j)) + B (-Real.log (L (k.succAbove j))))
    simp only [lengths, Fin.insertNth_apply_succAbove] at h
    exact h.integrable.const_mul _
  have hnonneg (j : Fin d) : 0 ≤ ∫ x in S, unitCost B (fiber S j x) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    have h := (lengths_mem A k hx).2 (k.succAbove j)
    rw [lengths, Fin.insertNth_apply_succAbove] at h
    exact add_nonneg (neg_nonneg.mpr (Real.log_nonpos h.1.le h.2)) (hB _)
  have hface (x : Pt d) (hx : x ∈ S) :
      edgeMean a p k k - normalFee a p k x =
        C * (gMean p c - disc p (powerSum p c x)) := by
    have hpos : (fun j => |(k.insertNth 1 x : Pt (d+1)) (k.succAbove j)|) = x := by
      ext j
      rw [Fin.insertNth_apply_succAbove, abs_of_nonneg ((unit_sub d (hs hx)).1 j)]
    rw [normalFee, edgeMean_eq ha hp, radial_eq ha hp k (Fin.insertNth_apply_same ..),
      hpos, mul_sub]
  have hdisc : (∫ x in S, edgeMean a p k k - normalFee a p k x) ≤
      ∑ j, marginal a p k (k.succAbove j) * ∫ x in S, unitCost B (fiber S j x) := by
    rw [setIntegral_congr_fun hS hface, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (htest k S hS hs) hC).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [marginal_eq ha hp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (qHat_bounds hp hc j).2 hC) (hnonneg j)
  rw [integral_sub he hn] at hdisc
  simp_rw [invoice_normal_eq]
  rw [integral_sub he (integrable_finsetSum _ hcost), integral_finsetSum _ hcost]
  simp_rw [integral_const_mul]
  linarith only [hdisc]

/-- The ten-dimensional price 1.431 and its actual entropy dual.
The dimension of the face itself need not be fixed for this implication. -/
theorem normal_cuts (ha : Positive a) (hg : Ten.governs r p) (hp : 1 < p) :
    NormalCuts a p 1.431 (Ten.B r) :=
  normal_cuts_of_test ha hp (Ten.B_nonneg hg.1)
    (fun k => ten_normal hg hp (relative_nonneg ha k))

end JointEntropy.Grid.Dec
