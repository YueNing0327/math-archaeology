import JointEntropy.AdaptiveMean
import JointEntropy.AdaptivePlane
import JointEntropy.AdaptiveHeight
import JointEntropy.AdaptiveCash
import JointEntropy.NarrowRow

/-! Sum only the physical contributions. The cutoff was chosen separately
on each line and at each positive power; it never occurs in these sums. -/

open MeasureTheory Set
namespace JointEntropy.Grid.Adaptive

variable {d m : ℕ} [NeZero m] {p : ℝ} {P : Low.Tariff} {w : Plan}
  {c : Pt d} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

private theorem axis_transfer (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w P p) (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    let E := Narrow.badBase I
    let v := Narrow.secondHt I
    0 ≤ qMean p c j * (projMass D j - Narrow.lateral P D I j) -
      qHat p c j * (projMass D j - Narrow.lateral P D (subgraph (Narrow.firstHt I)) j) +
      (1-w.α)*(zeroMarginal p c j * projMass E j) +
      w.α*w.A*(fraction p c j * blockVolume E v + ∑ x, collected p (zoom p c w.A) E v j x) -
      partMean p c j * blockVolume E v := by
  intro E v
  have hv (x : Cell d m) : 0 ≤ v x := (Narrow.secondHt_bounds I x).1
  have hm (x : Cell d m) (_ : x ∈ Finset.univ) :=
    transfer_mean w hp hc j E v x
      ((frac (line D j x))^2 - Narrow.area P (strip (line D j x)) (traceRows I j x))
      ((frac (line D j x))^2 - Narrow.area P (strip (line D j x))
        (traceRows (subgraph (Narrow.firstHt I)) j x))
      (fun _ hz => (plane_cell hd hi hs ht hp hz j x).1)
  have h := Finset.sum_nonneg hm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_depth E v hv] at h
  simpa only [projMass, Narrow.lateral, mul_assoc] using h

/-- The share α pays for the graph of A*v on the bad base, while its
complement pays only for the same graph at zero height. -/
theorem transfer_row [NeZero d] (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w P p) (hp : 1 < p) (hc : ∀ j, 0 < c j)
    (h₁ : Narrow.FirstProjection d m P p) :
    gMean p c * blockVolume D (rowLength I) + (∑ j, qMean p c j * Narrow.lateral P D I j) ≤
    graphPay p c D (Narrow.firstHt I) +
      Narrow.payTwo w.α w.A p c (Narrow.badBase I) (Narrow.secondHt I) := by
  have hc' : 0 ≤ c := fun j => (hc j).le
  have hf (x : Cell d m) : Narrow.firstHt I x ∈ Icc (0:ℝ) 1 :=
    firstHeight_mem zero_le_one (hs x)
  have hfirst := h₁ c hc' D (Narrow.firstHt I) (fun x => (hf x).1) (fun x => (hf x).2)
    (Narrow.firstHt_support hd)
  let E := Narrow.badBase I
  let v := Narrow.secondHt I
  have hv (x : Cell d m) : 0 ≤ v x := (Narrow.secondHt_bounds I x).1
  have hsecond := mul_le_mul_of_nonneg_left
    (collected_bound hp (zoom_nonneg p hc' w.pos) E v hv) (mul_nonneg w.ratio.1 w.pos.le)
  rw [mul_assoc w.α w.A (graphPay _ _ _ _), graphPay_scale hp hc' w.pos E v hv] at hsecond
  have hzero := mul_le_mul_of_nonneg_left (zero_projection hp hc' E) (sub_nonneg.mpr w.ratio.2)
  have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => axis_transfer hd hi hs ht hp hc' j)
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h hfirst
  rw [partMean_sum hp hc, fraction_sum hp hc, one_mul] at h
  rw [Narrow.blockVolume_split hd, Narrow.payTwo]
  dsimp only [E, v] at hsecond hzero
  linarith only [h, hfirst, hsecond, hzero]

end JointEntropy.Grid.Adaptive
