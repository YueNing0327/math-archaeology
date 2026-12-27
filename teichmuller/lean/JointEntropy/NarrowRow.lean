import JointEntropy.NarrowLedger
import JointEntropy.NarrowMean
import JointEntropy.TransferRow

/-! Summing the two charges for a general split. The paid coefficient
of the second height is αA; only the projection uses αηA. -/
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Grid.Narrow

variable {d m : ℕ} {p : ℝ} {P : Low.Tariff} {w : Split}
    {c : Pt d} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

theorem firstHt_support (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x) (x : Cell d m) :
    x ∈ D ↔ 0 < firstHt I x := by
  rw [hd]
  have hv := secondHt_bounds I x
  change 0 < rowLength I x ↔ 0 < rowLength I x - secondHt I x
  constructor <;> intro h <;> linarith only [hv.1, hv.2, h]

variable [NeZero m] [NeZero d]

theorem two_bills (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w P p) (hp : 1 < p) (hc : ∀ j, 0 < c j) :
    gMean p c * blockVolume D (rowLength I) + (∑ j, qMean p c j * lateral P D I j) ≤
    billOne p c D (firstHt I) P + billTwo w p c (badBase I) (secondHt I) := by
  have hc' : 0 ≤ c := fun j => (hc j).le
  let E := badBase I
  let v := secondHt I
  let b := zoom p c (w.η*w.A)
  have hb (j : Fin d) : 0 < b j := div_pos (hc j) (Real.rpow_pos_of_pos (mul_pos w.scale w.pos) _)
  have hm (j : Fin d) (_ : j ∈ Finset.univ) :=
    transfer_mean w hp hc' j (projMass D j - lateral P D I j)
      (projMass D j - lateral P D (subgraph (firstHt I)) j)
      (projMass E j) (widthCharge p E v j) (blockVolume E v)
      (fun _ _ hz => (plane_ledger hd hi hs ht hp (Real.rpow_pos_of_pos hz (1/p)) j).1)
  have h := Finset.sum_nonneg hm
  simp only [mul_sub, add_mul, sub_mul, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h
  rw [partMean_sum hp hc, partMean_sum hp hb] at h
  unfold billOne billTwo projected
  simp only [blockVolume_scale w.scale,
    widthCharge_scale w.scale, blockVolume_split hd,
    mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div]
  dsimp only [E,v,b] at h
  have cancel (X : ℝ) : w.α*(w.η*w.A)*(X/w.η) = w.α*w.A*X := by
    have := w.scale
    field_simp
  rw [mul_add (w.α*(w.η*w.A)), mul_sub (w.α*(w.η*w.A)), cancel, cancel]
  linarith only [h]

theorem transfer_row (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w P p) (hp : 1 < p) (hc : ∀ j, 0 < c j)
    (h₁ : FirstProjection d m P p) :
    gMean p c * blockVolume D (rowLength I) + (∑ j, qMean p c j * lateral P D I j) ≤
    graphPay p c D (firstHt I) + payTwo w.α w.A p c (badBase I) (secondHt I) := by
  have hc' : 0 ≤ c := fun j => (hc j).le
  have hf (x : Cell d m) : firstHt I x ∈ Icc (0:ℝ) 1 :=
    firstHeightAt_mem (by norm_num : (1/6:ℝ) ∈ Icc (1/6) 0.173) zero_le_one (hs x)
  refine (two_bills hd hi hs ht hp hc).trans (add_le_add ?_ ?_)
  · exact h₁ c hc' D _ (fun x => (hf x).1) (fun x => (hf x).2) (firstHt_support hd)
  · exact second_share_le hp hc' w.scale w.pos w.ratio _ _ (fun x => (secondHt_bounds I x).1)

end JointEntropy.Grid.Narrow
