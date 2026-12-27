import JointEntropy.MinAxisDefs

/-! Open grid intervals at the scale of the first coordinate. Pointwise
membership is unchanged by pulling back both the tile and the line. -/
namespace JointEntropy.Grid.MinAxis
open Set MeasureTheory
open scoped Classical

variable {m : ℕ} {x y : ℝ} {i j : Fin m} {X : Set (Fin m)}

theorem tile_meas (x : ℝ) (i : Fin m) : MeasurableSet (tile x i) :=
  (segment_measurable i).preimage (measurable_id.div_const x⁻¹)

theorem tile_sub (hx : 0 < x) (i : Fin m) : tile x i ⊆ Ioi 0 :=
  fun _ hy => (div_pos_iff_of_pos_right (inv_pos.mpr hx)).mp (segment_sub i hy).1

theorem tile_disjoint (x : ℝ) (hij : i ≠ j) : Disjoint (tile x i) (tile x j) :=
  disjoint_left.mpr fun _ hi hj => disjoint_left.mp (segment_disjoint hij) hi hj

theorem stretch_meas (x : ℝ) (X : Set (Fin m)) : MeasurableSet (stretch x X) :=
  (strip_measurable X).preimage (measurable_id.div_const x⁻¹)

theorem stretch_sub (hx : 0 < x) (X : Set (Fin m)) : stretch x X ⊆ Ioi 0 :=
  fun _ hy => (div_pos_iff_of_pos_right (inv_pos.mpr hx)).mp (strip_sub X hy).1

theorem mem_stretch : y ∈ stretch x X ↔ ∃ i ∈ X, y ∈ tile x i :=
  mem_strip (x := y / x⁻¹)

theorem stretch_volume (hx : 0 < x) (X : Set (Fin m)) :
    volume.real (stretch x X) = nlen x X := by
  rw [stretch, dilate_volume (inv_pos.mpr hx), strip_volume, nlen, div_eq_inv_mul]

theorem tile_volume (hx : 0 < x) (i : Fin m) :
    volume.real (tile x i) = wid m x := by
  rw [tile, dilate_volume (inv_pos.mpr hx), segment_length, wid, div_eq_inv_mul (1/(m:ℝ)) x]

theorem stretch_finite (hx : 0 < x) (X : Set (Fin m)) :
    volume (stretch x X) ≠ ⊤ := by
  rw [stretch, dilate_ennreal (inv_pos.mpr hx)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top_of_subset (strip_sub X) measure_Ioo_lt_top.ne)

theorem stretch_track (hx : 0 < x) (h : nz X) : Cross.Track (stretch x X) where
  meas := stretch_meas x X
  sub := stretch_sub hx X
  finite := stretch_finite hx X
  pos := by rw [stretch_volume hx]; exact div_pos h hx

theorem nlen_sum (x : ℝ) (X : Set (Fin m)) :
    nlen x X = ∑ _i ∈ X.toFinset, wid m x := by
  rw [Finset.sum_const, nsmul_eq_mul, nlen, wid, frac, ncard_eq_toFinset_card']
  ring

end JointEntropy.Grid.MinAxis
