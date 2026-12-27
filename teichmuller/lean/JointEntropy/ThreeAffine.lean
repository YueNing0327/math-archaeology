import JointEntropy.ThreeDefs

/-! Restriction to a straight line in a fixed face preserves convexity.
For monotonicity only the varying coordinate must be nonnegative. -/

open Teichmuller Set
namespace JointEntropy.Grid.Three

variable {a : Table 3} {p : ℝ}

theorem tangent_convex (ha : Positive a) (hp : 1 < p)
    (k : Fin 3) (i : Fin 2) (y : Pt 1) :
    ConvexOn ℝ univ (fun t => tangentFee a p k i (i.insertNth t y)) := by
  let X (t : ℝ) : Point 3 := k.insertNth 1 (i.insertNth t y)
  refine ⟨convex_univ, ?_⟩
  intro s _ t _ u v hu hv huv
  have he : X (u • s + v • t) = u • X s + v • X t := by
    funext j
    revert j
    refine k.forall_iff_succAbove.mpr ⟨?_, ?_⟩
    · simp [X, huv]
    refine i.forall_iff_succAbove.mpr ⟨?_, ?_⟩
    · simp [X]
    intro j
    simp only [X, Pi.add_apply, Pi.smul_apply, Fin.insertNth_apply_succAbove,
      smul_eq_mul, ← add_mul, huv, one_mul]
  change weight a p (k.succAbove i) (X (u • s + v • t)) ≤ _
  rw [he]
  exact (weight_convex ha.nonneg hp.le (k.succAbove i)).2
    (mem_univ (X s)) (mem_univ (X t)) hu hv huv

theorem tangent_mono (ha : Positive a) (hp : 1 < p)
    (k : Fin 3) (i : Fin 2) (y : Pt 1) :
    MonotoneOn (fun t => tangentFee a p k i (i.insertNth t y)) (Ici 0) := by
  intro s hs t ht hst
  unfold tangentFee
  refine weight_abs_mono ha.nonneg hp.le _ ?_
  refine k.forall_iff_succAbove.mpr ⟨?_, ?_⟩
  · simp
  refine i.forall_iff_succAbove.mpr ⟨?_, ?_⟩
  · simpa only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
      abs_of_nonneg (mem_Ici.mp hs), abs_of_nonneg (mem_Ici.mp ht)] using hst
  intro j
  simp

end JointEntropy.Grid.Three
