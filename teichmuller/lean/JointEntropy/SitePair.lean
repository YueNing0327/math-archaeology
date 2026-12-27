import JointEntropy.SitePairGrid
import JointEntropy.SiteShadow
import JointEntropy.SiteShadowCap

/-! triangle.md §2. The two shadows partition the occupied rectangle.
The directional holes cost at most the two first moments minus that
occupied area. The two remaining half squares pay the area a second time. -/
open Set
namespace JointEntropy.Grid.Site
open Quart
variable {d m : ℕ} {p : ℝ}

theorem pair_plane [NeZero m] (hp : 1 < p) (I J : Rows m)
    (h : ∀ x y, x ∈ I y ↔ y ∈ J x) :
    2*sheetArea I ≤ planePrice p I + planePrice p J := by
  have hs := shadow_sum I J h
  have hI := shadow_cap hp I J h
  have hJ := shadow_cap hp J I (fun x y => (h y x).symm)
  have hxy := sheet_le I J h
  rw [planePrice, planePrice, B_one (deck I), B_one (deck J)]
  linarith only [hs, hI, hJ, hxy, sq_nonneg (frac (deck I)-frac (deck J)),
    B_nonneg (poor I) zero_le_one, B_nonneg (poor J) zero_le_one]

theorem pair {d m : ℕ} [NeZero d] [NeZero m] {p : ℝ} (hp : 1 < p)
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j l : Fin d)
    (he : (i.succAbove j).succAbove l = i) :
    2*Quart.V A ≤ Aprice p A i j + Aprice p A (i.succAbove j) l := by
  let r := i.succAbove j
  have h (x : Cell (d+1) m) :=
    pair_plane hp (matrix A i j (i.removeNth x)) (matrix A r l (r.removeNth x))
      (matrix_flip A rfl he x)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => h x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, matrix_sum A i j sheetArea,
    matrix_sum A i j (planePrice p), matrix_sum A r l (planePrice p), mul_left_comm,
    ← mul_add] at hsum
  have hv : Quart.V A = ∑ x, sheetArea (matrix A i j x) :=
    (Quart.lift hp A i j (fun _ => 0)).2.1
  rw [hv, price_matrix, price_matrix]
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ))).mp hsum

end JointEntropy.Grid.Site
