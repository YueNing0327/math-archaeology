import JointEntropy.CutNormalBill
import JointEntropy.CutLengths

/-! Settle all rows of one grid patch. The only unproved row type in
the last implication is tangential. -/
open MeasureTheory Set Teichmuller
namespace JointEntropy.Grid

variable {d : ℕ} {p F : ℝ} {a : Table (d+1)} {B : ℝ → ℝ}

def NormalCuts (a : Table (d+1)) (p F : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ (k : Fin (d+1)) (m : ℕ) [NeZero m] (A : Set (Cell d m)),
    (∫ x in region A, rowInvoice a p k F B k (lengths k (region A) x)) ≤
      ∫ x in region A, normalFee a p k x

theorem faceCuts_of_rows (ha : Positive a) (hp : 1 < p)
    (hsafe : PriceSafe a p F B) (hn : NormalCuts a p F B) (ht : TangentialCuts a p F B) :
    FaceCuts a p (∑ i, rowMean a p i) := by
  intro k m _ A
  let S := region A
  let C : Pt (d+1) := k.insertNth (∫ x in S, normalFee a p k x)
    (fun i => gridCost (tangentFee a p k i) i A)
  have hm : MeasurableSet S := region_measurable A
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset (region_sub A) (by rw [unit_volume]; simp)
  have hf' : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hf
  have hC (i : Fin (d+1)) :
      (∫ x in S, rowInvoice a p k F B i (lengths k S x)) ≤ C i := by
    refine Fin.succAboveCases k ?_ (fun j => ?_) i
    · unfold C
      rw [Fin.insertNth_apply_same]
      exact hn k m A
    · unfold C
      rw [Fin.insertNth_apply_succAbove]
      exact ht k m A j
  have hx := hsafe.settle (μ := volume.restrict S) ha hp.le k (lengths k S) C
    ((ae_restrict_mem hm).mono fun _ hy => lengths_mem A k hy)
    (fun i => lengths_integrable A k (rowInvoice a p k F B i)) hC
  rw [Fin.sum_univ_succAbove C k, measureReal_def, Measure.restrict_apply_univ] at hx
  simp only [C, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hx
  rw [integral_sub (integrableOn_const hf) ((unit_integrable
    (normalFee_continuous ha hp k)).mono_set (region_sub A)), setIntegral_const,
    smul_eq_mul, sub_le_iff_le_add', measureReal_def]
  exact hx

theorem mid_normal_cuts (hd : 10 ≤ d) (ha : Positive a) (hp : p ∈ Ioc 1 (Teichmuller.R (d+1))) :
    NormalCuts a p 1.377 (midB (((d+1:ℕ):ℝ)-2)) := by
  intro k m _ A
  have hcast : ((d+1:ℕ):ℝ)-2 = ((d-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    ring
  have hp' : p ∈ Ioc 1 (Teichmuller.R (d-1+2)) := by rwa [show d-1+2=d+1 by omega]
  rw [hcast]
  exact normal_row (by omega) hp' ha k (region_measurable A) (region_sub A)

theorem mid_face_cuts (hd : 10 ≤ d) (hp : p ∈ Ioc 1 (Teichmuller.R (d+1)))
    (ha : Positive a) (hb : InBalance a p)
    (ht : TangentialCuts a p 1.377 (midB (((d+1:ℕ):ℝ)-2))) :
    FaceCuts a p (∑ i, rowMean a p i) :=
  faceCuts_of_rows ha hp.1 (hb.mid_safe ha hp.1.le (by omega)) (mid_normal_cuts hd ha hp) ht

end JointEntropy.Grid

