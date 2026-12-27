import JointEntropy.RefinedMean
import JointEntropy.RefinedPlane
import JointEntropy.HexHeight
import JointEntropy.AdaptiveRow

open MeasureTheory Set
namespace JointEntropy.Grid.Refined
open JointEntropy.Grid.Adaptive (Plan fraction sum_depth collected collected_bound fraction_sum)
variable {d m : ℕ} [NeZero m] {p : ℝ} {w : Plan}
  {c : Pt d} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

private theorem axis_transfer (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w p) (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    let E := Six.badBase I
    let v := Six.secondHt I
    0 ≤ qMean p c j * (projMass D j - Six.lateral D I j) -
      qHat p c j * (projMass D j - Six.lateral D (subgraph (Six.firstHt I)) j) +
      (1-w.α)*(zeroMarginal p c j * projMass E j) +
      w.α*w.A*(fraction p c j * blockVolume E v + ∑ x, collected p (zoom p c w.A) E v j x) -
      partMean p c j * blockVolume E v := by
  intro E v
  have hv (x : Cell d m) : 0 ≤ v x := (Six.secondHt_bounds I x).1
  have hm (x : Cell d m) (_ : x ∈ Finset.univ) :=
    transfer_mean w hp hc j E v x
      ((frac (line D j x))^2 - Six.area (strip (line D j x)) (traceRows I j x))
      ((frac (line D j x))^2 - Six.area (strip (line D j x))
        (traceRows (subgraph (Six.firstHt I)) j x))
      (fun _ hz => (plane_cell hd hi hs ht hp hz j x).1)
  have h := Finset.sum_nonneg hm
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_depth E v hv] at h
  simpa only [projMass, Six.lateral, mul_assoc] using h

/-- The share α pays for the graph of A*v on the bad base, while its
complement pays only for the same graph at zero height. -/
theorem transfer_row [NeZero d] (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w p) (hp : 1 < p) (hc : ∀ j, 0 < c j)
    (h₁ : Six.FirstProjection d m p) :
    gMean p c * blockVolume D (rowLength I) + (∑ j, qMean p c j * Six.lateral D I j) ≤
    graphPay p c D (Six.firstHt I) +
      Six.payTwo w.α w.A p c (Six.badBase I) (Six.secondHt I) := by
  have hc' : 0 ≤ c := fun j => (hc j).le
  have hf (x : Cell d m) : Six.firstHt I x ∈ Icc (0:ℝ) 1 :=
    by
      obtain ⟨hv,hv'⟩ := Six.secondHt_bounds I x
      have hl : rowLength I x ≤ 1 := by
        simpa [rowLength] using measureReal_mono (μ := volume) (hs x) measure_Ioo_lt_top.ne
      change rowLength I x - Six.secondHt I x ∈ Icc (0:ℝ) 1
      constructor <;> linarith only [hv,hv',hl]
  have hfirst := h₁ c hc' D (Six.firstHt I) (fun x => (hf x).1) (fun x => (hf x).2)
    (by
      intro x
      rw [hd]
      have hv := Six.secondHt_bounds I x
      change 0 < rowLength I x ↔ 0 < rowLength I x - Six.secondHt I x
      constructor <;> intro h <;> linarith only [hv.1,hv.2,h])
  let E := Six.badBase I
  let v := Six.secondHt I
  have hv (x : Cell d m) : 0 ≤ v x := (Six.secondHt_bounds I x).1
  have hsecond := mul_le_mul_of_nonneg_left
    (collected_bound hp (zoom_nonneg p hc' w.pos) E v hv) (mul_nonneg w.ratio.1 w.pos.le)
  rw [mul_assoc w.α w.A (graphPay _ _ _ _), graphPay_scale hp hc' w.pos E v hv] at hsecond
  have hzero := mul_le_mul_of_nonneg_left (zero_projection hp hc' E) (sub_nonneg.mpr w.ratio.2)
  have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => axis_transfer hd hi hs ht hp hc' j)
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at h hfirst
  rw [partMean_sum hp hc, fraction_sum hp hc, one_mul] at h
  rw [Six.blockVolume_split hd, Six.payTwo]
  dsimp only [E, v] at hsecond hzero
  linarith only [h, hfirst, hsecond, hzero]

end JointEntropy.Grid.Refined


