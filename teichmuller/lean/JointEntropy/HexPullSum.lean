import JointEntropy.HexGridTest

/-! Pull a finite sum of label masses back to the original row base. -/
open MeasureTheory Set
namespace JointEntropy.Hex

theorem pull_sum {ι : Type*} [DecidableEq ι] {U : Set ℝ} {L : ℝ → ι}
    (S : Finset ι) (hu : volume U ≠ ⊤)
    (hm : ∀ i, MeasurableSet {y | y ∈ U ∧ L y ∈ ({i} : Finset ι)}) :
    (∑ i ∈ S, volume.real {y | y ∈ U ∧ L y ∈ ({i} : Finset ι)}) =
      volume.real {y | y ∈ U ∧ L y ∈ S} := by
  let A (i : ι) := {y | y ∈ U ∧ L y ∈ ({i} : Finset ι)}
  have hd : Set.PairwiseDisjoint (↑S) A := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij
      ((Finset.mem_singleton.mp hi.2).symm.trans (Finset.mem_singleton.mp hj.2))
  have hf (i : ι) : volume (A i) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hy => hy.1) hu
  have he : (⋃ i ∈ S, A i) = {y | y ∈ U ∧ L y ∈ S} := by
    ext y
    simp [A, and_comm]
  exact (measureReal_biUnion_finset hd (fun i _ => hm i) (fun i _ => hf i)).symm.trans
    (congrArg volume.real he)

end JointEntropy.Hex
