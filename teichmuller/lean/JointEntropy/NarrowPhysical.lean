import JointEntropy.NarrowInvoice
import JointEntropy.NarrowNormal
import JointEntropy.LowPrice

/-!
# From the 1/6 normal-line estimate to physical face cuts

The normal and tangential rows use the same vector of corrected lengths.
The normalized coefficient qHat is replaced by the true marginal only
after multiplying by the nonnegative section cost.
-/

open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid.Narrow

variable {d : ℕ} {p : ℝ} {a : Table (d+1)} {P : Low.Tariff} {S : Set (Pt d)}

theorem invoice_normal_eq (a : Table (d+1)) (p : ℝ) (k : Fin (d+1))
    (P : Low.Tariff) (S : Set (Pt d)) (x : Pt d) :
    rowInvoice a p k P.F P.B k (lengths k S x) =
      edgeMean a p k k - ∑ j, marginal a p k (k.succAbove j)*unitCost P (fiber S j x) := by
  rw [rowInvoice, Fin.sum_univ_succAbove _ k,
    show marginal a p k k = 0 by simp [marginal], zero_mul, zero_add, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl (fun j _ => ?_))
  simp only [rowQuote, ite_true, lengths, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, div_one, unitCost, verticalCost]
  ring

/-- Physical normal row on arbitrary measurable patches of the unit cube. -/
theorem normal_row (ha : Positive a) (hp : 1 < p) (hl : Low.LineTest P p)
    (k : Fin (d+1)) (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    (∫ x in S, rowInvoice a p k P.F P.B k (lengths k S x)) ≤
      ∫ x in S, normalFee a p k x := by
  let C := (a k k)^(1/p)
  let c := relative a k
  have hc := relative_nonneg ha k
  have hC : 0 ≤ C := Real.rpow_nonneg (ha k k).le _
  have hfi : volume S ≠ ⊤ := measure_ne_top_of_subset hs (by rw [unit_volume]; simp)
  have he : Integrable (fun _ => edgeMean a p k k) (volume.restrict S) :=
    integrableOn_const hfi
  have hn : Integrable (normalFee a p k) (volume.restrict S) :=
    (unit_integrable (normalFee_continuous ha hp k)).mono_set hs
  have hcost (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun x => marginal a p k (k.succAbove j)*unitCost P (fiber S j x))
        (volume.restrict S) := (invoice_eq P hS hs j).1.integrable.const_mul _
  have hnonneg (j : Fin d) : 0 ≤ ∫ x in S, unitCost P (fiber S j x) :=
    integral_nonneg fun x => unitCost_nonneg P (invoice_fiber_sub hs j x)
  have hface (x : Pt d) (hx : x ∈ S) :
      edgeMean a p k k - normalFee a p k x =
        C * (gMean p c - disc p (powerSum p c x)) := by
    have hpos : (fun j => |(k.insertNth 1 x : Pt (d+1)) (k.succAbove j)|) = x := by
      ext j
      rw [Fin.insertNth_apply_succAbove, abs_of_nonneg ((unit_sub d (hs hx)).1 j)]
    rw [normalFee, edgeMean_eq ha hp, radial_eq ha hp k (Fin.insertNth_apply_same ..),
      hpos, mul_sub]
  have hdisc : (∫ x in S, edgeMean a p k k - normalFee a p k x) ≤
      ∑ j, marginal a p k (k.succAbove j) * ∫ x in S, unitCost P (fiber S j x) := by
    rw [setIntegral_congr_fun hS hface, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (normal hl hp hc S hS hs) hC).trans ?_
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

/-- Settle the common physical tariff on all rows of one face. -/
theorem face_cuts (ha : Positive a) (hp : 1 < p) (hs : PriceSafe a p P.F P.B)
    (hl : Low.LineTest P p) (ht : TangentialCuts a p P) :
    FaceCuts a p (∑ i, rowMean a p i) := by
  intro k m _ A
  let S := region A
  let C : Pt (d+1) := k.insertNth (∫ x in S, normalFee a p k x)
    (fun i => gridCost (tangentFee a p k i) i A)
  have hm : MeasurableSet S := region_measurable A
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset (region_sub A) (by rw [unit_volume]; simp)
  have hf' : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hf
  have hC (i : Fin (d+1)) :
      (∫ x in S, rowInvoice a p k P.F P.B i (lengths k S x)) ≤ C i := by
    refine Fin.succAboveCases k ?_ (fun j => ?_) i
    · unfold C
      rw [Fin.insertNth_apply_same]
      exact normal_row ha hp hl k hm (region_sub A)
    · unfold C
      rw [Fin.insertNth_apply_succAbove]
      exact ht k m A j
  have hx := hs.settle (μ := volume.restrict S) ha hp.le k (lengths k S) C
    ((ae_restrict_mem hm).mono fun _ hy => lengths_mem A k hy)
    (fun i => lengths_integrable A k (rowInvoice a p k P.F P.B i)) hC
  rw [Fin.sum_univ_succAbove C k, measureReal_def, Measure.restrict_apply_univ] at hx
  simp only [C, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hx
  rw [integral_sub (integrableOn_const hf) ((unit_integrable
    (normalFee_continuous ha hp k)).mono_set (region_sub A)), setIntegral_const,
    smul_eq_mul, sub_le_iff_le_add', measureReal_def]
  exact hx

end JointEntropy.Grid.Narrow
