import JointEntropy.TransferMean
import JointEntropy.TransferLedger
import JointEntropy.TransferSecond

/-! Sum the physical prices over all side coordinates. In particular V₂ is
paid only once: the sum of the fractional contributions is exactly G.
The first projection is needed only for a genuine subgraph. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid
variable {d m : ℕ} {p r : ℝ} {c : Pt d} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

theorem partMean_sum [NeZero d] (hp : 1 < p) (hc : ∀ j, 0 < c j) :
    ∑ j, partMean p c j = gMean p c := by
  have hc' : 0 ≤ c := fun j => (hc j).le
  unfold partMean gMean
  rw [← integral_finsetSum _ fun j _ => (partMean_integrable hp hc' j).integrable]
  apply setIntegral_congr_fun (unit_measurable d)
  intro u hu
  have hz : 0 < powerSum p c u := Finset.sum_pos (fun j _ =>
    mul_pos (hc j) (Real.rpow_pos_of_pos (abs_pos.mpr (hu j (mem_univ j)).1.ne') _))
      Finset.univ_nonempty
  dsimp only
  rw [← Finset.sum_mul, show (∑ j, coeff p c u j) = 1 from by
    unfold coeff
    rw [← Finset.sum_div]
    exact div_self hz.ne', one_mul]

theorem firstHt_support (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) (x : Cell d m) :
    x ∈ D ↔ 0 < firstHt I x := by
  rw [hd]
  have hv := secondHt_bounds I x
  change 0 < rowLength I x ↔ 0 < rowLength I x - secondHt I x
  constructor <;> intro h <;> linarith only [hv.1, hv.2, h]

variable [NeZero m] [NeZero d]

theorem two_bills (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (hc : ∀ j, 0 < c j) :
    gMean p c * blockVolume D (rowLength I) + (∑ j, qMean p c j * lateral r D I j) ≤
    billOne p c D (firstHt I) r + billTwo p c (badBase I) (secondHt I) := by
  have hp' : 1 < p := by linarith only [hp.1]
  have hc' : 0 ≤ c := fun j => (hc j).le
  let E := badBase I
  let v := secondHt I
  let b := zoom p c (0.818*11.48)
  have hb (j : Fin d) : 0 < b j := div_pos (hc j) (Real.rpow_pos_of_pos (by norm_num) _)
  have hm (j : Fin d) (_ : j ∈ Finset.univ) :=
    transfer_mean hp' hc' j (projMass D j - lateral r D I j)
      (projMass D j - lateral r D (subgraph (firstHt I)) j)
      (projMass E j) (widthCharge p E v j) (blockVolume E v)
      (fun _ _ hz => (plane_ledger hd hi hs hr hp (Real.rpow_pos_of_pos hz (1/p)) j).1)
  have h := Finset.sum_nonneg hm
  simp only [mul_sub, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [partMean_sum hp' hc, partMean_sum hp' hb] at h
  unfold billOne billTwo projected
  simp only [blockVolume_scale (by norm_num : (0:ℝ) < 0.818),
    widthCharge_scale (by norm_num : (0:ℝ) < 0.818), blockVolume_split hd,
    mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  dsimp only [E,v,b] at h
  norm_num at h ⊢
  linarith only [h]

theorem transfer_row (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (hc : ∀ j, 0 < c j)
    (h₁ : FirstProjection d m r p) :
    gMean p c * blockVolume D (rowLength I) + (∑ j, qMean p c j * lateral r D I j) ≤
    graphPay p c D (firstHt I) + payTwo p c (badBase I) (secondHt I) := by
  have hc' : 0 ≤ c := fun j => (hc j).le
  have hf (x : Cell d m) : firstHt I x ∈ Icc (0:ℝ) 1 :=
    firstHeightAt_mem (by norm_num) zero_le_one (hs x)
  refine (two_bills hd hi hs hr hp hc).trans (add_le_add ?_ ?_)
  · exact h₁ c hc' D _ (fun x => (hf x).1) (fun x => (hf x).2) (firstHt_support hd)
  · exact billTwo_le (by linarith only [hp.1]) hc' _ _ (fun x => (secondHt_bounds I x).1)

end JointEntropy.Grid
