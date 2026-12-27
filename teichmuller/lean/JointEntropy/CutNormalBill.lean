import JointEntropy.CutDefs
import JointEntropy.GridPhysical
import JointEntropy.CutPull

/-! Ledger for the actual signed-face average, applied to a positive
orthant cut. The qHat rebate is retained up to the final normal row. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid
variable {d r : ℕ} {a : Table (d+1)} {p : ℝ} {S : Set (Pt d)}

theorem invoice_normal_eq (a : Table (d+1)) (p : ℝ) (k : Fin (d+1))
    (F : ℝ) (B : ℝ → ℝ) (S : Set (Pt d)) (x : Pt d) :
    rowInvoice a p k F B k (lengths k S x) =
      edgeMean a p k k - ∑ j, marginal a p k (k.succAbove j)*unitCost B (fiber S j x) := by
  rw [rowInvoice, Fin.sum_univ_succAbove _ k,
    show marginal a p k k = 0 by simp [marginal], zero_mul, zero_add, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl (fun j _ => ?_))
  simp only [rowQuote, ite_true, lengths, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, div_one, unitCost, midVerticalCost]
  ring

theorem normal_row (hr : 9 ≤ r) (hp : p ∈ Ioc 1 (Teichmuller.R (r+2)))
    (ha : Positive a) (k : Fin (d+1)) (hS : MeasurableSet S) (hs : S ⊆ unit d) :
    (∫ x in S, rowInvoice a p k 1.377 (midB r) k (lengths k S x)) ≤
      ∫ x in S, normalFee a p k x := by
  have hr' : (9:ℝ) ≤ r := by exact_mod_cast hr
  have hfi : volume S ≠ ⊤ := measure_ne_top_of_subset hs (by rw [unit_volume]; simp)
  have he : Integrable (fun _ => edgeMean a p k k) (volume.restrict S) :=
    integrableOn_const hfi
  have hn : Integrable (normalFee a p k) (volume.restrict S) :=
    (unit_integrable (normalFee_continuous ha hp.1 k)).mono_set hs
  have hcost (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun x => marginal a p k (k.succAbove j)*unitCost (midB r) (fiber S j x))
        (volume.restrict S) := (invoice_eq hr' hS hs j).1.integrable.const_mul _
  have h := normal_physical hr hp ha k hS hs
  change (∫ x in S, edgeMean a p k k - normalFee a p k x) ≤ _ at h
  rw [integral_sub he hn] at h
  simp_rw [invoice_normal_eq]
  rw [integral_sub he (integrable_finsetSum _ hcost), integral_finsetSum _ hcost]
  simp_rw [integral_const_mul]
  linarith only [h]

end JointEntropy.Grid

