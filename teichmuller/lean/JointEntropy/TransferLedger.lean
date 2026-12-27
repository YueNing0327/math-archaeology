import JointEntropy.TransferPlane
import JointEntropy.TransferLevel
import JointEntropy.TransferHeight

/-! Sum the two physical plane bounds over repeated line coordinates.
The integral in the last term is converted by scan_volume, then restricted
to the bad base. Neither operation introduces a second height factor. -/
noncomputable section
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {d m : ℕ} {r p z : ℝ} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

theorem trace_firstRows (I : Cell d m → Set ℝ) (k : Fin d) (x : Cell d m) :
    firstRowsAt 0.173 (traceRows I k x) = traceRows (subgraph (firstHt I)) k x :=
  scan_first (fun i => I (update x k i))

theorem sum_plane_net [NeZero m] (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hp : 1 < p) (k : Fin d) :
    (∑ x, planeNet r p z (strip (line D k x)) (traceRows I k x)) =
      projMass D k - lateral r D I k -
      midShortH p z * (projMass D k - lateral r D (subgraph (firstHt I)) k) +
      midShortD p z * projMass (badBase I) k -
      midShortH₂ p z * widthCharge p (badBase I) (secondHt I) k +
      midShortS p z * blockVolume (badBase I) (secondHt I) := by
  have hsub := bad_subset hd
  simp only [planeNet, strip_volume, trace_bad hsub, trace_firstRows, trace_T2 hp hsub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, scan_volume,
    blockVolume_second hd, projMass, lateral, widthCharge]

theorem plane_ledger [NeZero m] (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (hr : 9 ≤ r) (hp : p ∈ Icc (5:ℝ) 6.07) (hz : 0 < z) (k : Fin d) :
    let E := badBase I
    let v := secondHt I
    let f := firstHt I
    0 ≤ projMass D k - lateral r D I k -
      midShortH p z * (projMass D k - lateral r D (subgraph f) k) +
      midShortD p z * projMass E k - midShortH₂ p z * widthCharge p E v k +
      midShortS p z * blockVolume E v ∧
    lateral r D I k ≤ projMass D k + projMass E k := by
  have hrow (x : Cell d m) := plane_unscaled
    (strip_measurable (line D k x)) (strip_sub _)
    (scan_sub (I := fun i => I (update x k i)) (fun i => hs _))
    (scan_graph (fun i => hi _)) hr hp hz
  dsimp only
  constructor
  · rw [← sum_plane_net hd (by linarith only [hp.1] : 1 < p)]
    exact Finset.sum_nonneg fun x _ => (hrow x).1
  · rw [projMass, projMass, ← Finset.sum_add_distrib, lateral]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← strip_volume (line D k x), ← trace_bad (bad_subset hd) k x]
    exact (hrow x).2

end JointEntropy.Grid
