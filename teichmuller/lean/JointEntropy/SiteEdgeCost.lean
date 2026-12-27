import JointEntropy.SiteEdgeDefs

/-! Full-scale normalization on a fixed face. A grid point contributes
one seat per base cell; the actual section, not a filled prefix, supplies
the height on that seat. -/
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp

variable {d m : ℕ}

theorem wall_one [NeZero m] (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1))
    (D : Set (Cell d m)) (f : Fibres d m) :
    (m:ℝ)^d*realWall p c k D f 1 = seatsPay p c k D f := by
  rw [realWall, weightSum_eq, Finset.mul_sum, seatsPay]
  exact Finset.sum_congr rfl fun x _ => by rw [productBox_one, avg_eq_box]

theorem stands_slices [NeZero m] (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    stands (foot A i) (slices A i) := by
  intro x hx
  by_contra hne
  have hcard : 0 < (slices A i x).ncard :=
    (ncard_pos (slices A i x).toFinite).mpr (nonempty_iff_ne_empty.mpr hne)
  apply hx
  change 0 < volume.real (strip (slices A i x))
  rw [strip_volume, frac]
  exact div_pos (Nat.cast_pos.mpr hcard) (Nat.cast_pos.mpr (NeZero.pos m))

theorem width_one_slices [NeZero m] (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    (m:ℝ)^d * widthSum (slices A i) 1 =
      blockVolume (foot A i) (rowLength (tracks A i)) := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [widthSum, Finset.mul_sum, blockVolume, weightSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mass, width_one, len_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hm),
    one_mul]
  by_cases hx : x ∈ foot A i
  · rw [indicator_of_mem hx, rowLength, tracks, strip_volume]
  · rw [indicator_of_notMem hx, stands_slices A i x hx]
    simp [frac]

theorem blank_width (d m : ℕ) : widthSum (blank d m) 1 = 0 := by
  simp [widthSum, blank, len_one, frac]

theorem blank_cost (p : ℝ) (k : Fin d) : lossCost p (blank d m) k 1 = 0 := by
  have he (x : Cell d m) (j : Fin m) : line (sectionAt (blank d m) j) k x = ∅ := by
    ext i
    simp [line, sectionAt, blank]
  have hz (u : ℝ) : scaled p (∅ : Set (Fin m)) u = 0 := by
    simp [scaled, strip, dilation, Cross.angle, Cross.tailLen, Cross.ω]
  simp [lossCost, tax, axes, he, hz]

end JointEntropy.Grid.Site
