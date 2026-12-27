import JointEntropy.MergeDefs

/-! Removing the face coordinate and the row axis in either order gives
the same ordered base. Thus the two kinds of marginal use the same
diagonal scale, with the corresponding indices in the relative row. -/

open Teichmuller
namespace JointEntropy.Grid

variable {d : ℕ} {a : Table (d+2)} {p : ℝ}

theorem cross_eq (k : Fin (d+2)) (i : Fin (d+1)) :
    (axis k i).succAbove (crossIndex k i) = k :=
  (Fin.exists_succAbove_eq (k.ne_succAbove i)).choose_spec

theorem crossIndex_eq_predAbove (k : Fin (d+2)) (i : Fin (d+1)) :
    crossIndex k i = i.predAbove k :=
  Fin.succAbove_right_inj.mp ((cross_eq k i).trans
    (Fin.succAbove_succAbove_predAbove k i).symm)

theorem side_eq (k : Fin (d+2)) (i : Fin (d+1)) (j : Fin d) :
    (axis k i).succAbove ((crossIndex k i).succAbove j) = side k i j := by
  rw [crossIndex_eq_predAbove]
  exact Fin.succAbove_succAbove_succAbove_predAbove k i j

theorem cross_marginal (ha : Positive a) (hp : 1 < p) (k : Fin (d+2)) (i : Fin (d+1)) :
    marginal a p (axis k i) k =
      selfScale a k i p * qMean p (core a k i) (crossIndex k i) := by
  have h := marginal_eq ha hp (axis k i) (crossIndex k i)
  rw [cross_eq] at h
  exact h

theorem side_marginal (ha : Positive a) (hp : 1 < p) (k : Fin (d+2)) (i : Fin (d+1))
    (j : Fin d) :
    marginal a p (axis k i) (side k i j) =
      selfScale a k i p * qMean p (core a k i) ((crossIndex k i).succAbove j) := by
  have h := marginal_eq ha hp (axis k i) ((crossIndex k i).succAbove j)
  rw [side_eq] at h
  exact h

end JointEntropy.Grid

