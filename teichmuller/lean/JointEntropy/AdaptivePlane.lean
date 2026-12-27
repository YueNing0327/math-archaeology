import JointEntropy.AdaptiveDefs
import JointEntropy.NarrowScale
import JointEntropy.NarrowHeight
import JointEntropy.LowArea

/-! The cutoff may depend on the line and on the physical coordinate.
It is retained through the unit-mass normalization; in particular, no
division by η is needed, even at the limiting cutoff η = 0. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace JointEntropy.Grid.Adaptive
variable {P : Low.Tariff} {w : Plan} {p z : ℝ}

section
variable {U : Set ℝ} {I : ℝ → Set ℝ}

def planeNet (w : Plan) (η : ℝ) (P : Low.Tariff) (p z : ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  let l := volume.real U
  let b := Narrow.badWidth U I
  let v := fun y => height (1/6) (I y)
  l^2-Narrow.area P U I - midShortH p z * (l^2-Narrow.area P U (firstRows I)) +
    D₀ w η p z*b^2 - H₂ w η p z * rawT2 b p (volume.restrict U) v +
    S w η p z*(∫ y in U, v y)

private theorem scale_sub {a : ℝ} (ha : 0 < a) (h : U ⊆ Ioo 0 1) :
    dilation a U ⊆ Ioo 0 a := by
  intro y hy
  have ht := h (show y/a ∈ U from hy)
  exact ⟨(div_pos_iff_of_pos_right ha).mp ht.1, (div_lt_one ha).mp ht.2⟩

theorem plane_unscaled
    (hU : MeasurableSet U) (hUs : U ⊆ Ioo 0 1)
    (hs : ∀ y, I y ⊆ Ioo 0 1)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hfin : (Set.range I).Finite)
    (ht : SheetTest w P p) (_hp : 1 < p) (hz : 0 < z) :
    (∃ η : ℝ, 0 ≤ η ∧ 0 ≤ planeNet w η P p z U I) ∧
    Narrow.area P U I ≤ (volume.real U)^2 + (Narrow.badWidth U I)^2 := by
  by_cases hu : volume U = 0
  · refine ⟨⟨0, le_rfl, ?_⟩, ?_⟩ <;>
      simp [planeNet,Narrow.area_vanish hu,Narrow.badWidth, Measure.restrict_eq_zero.mpr hu,
        measureReal_def,hu,rawT2,level]
  have hf : volume U ≠ ⊤ := ((measure_mono hUs).trans_lt (by simp)).ne
  have hl : 0 < volume.real U := ENNReal.toReal_pos hu hf
  let a := (volume.real U)⁻¹
  have ha : 0 < a := inv_pos.mpr hl
  have hal : a * volume.real U = 1 := inv_mul_cancel₀ hl.ne'
  have hU' : MeasurableSet (dilation a U) := (measurable_id'.div_const a) hU
  have he : volume (dilation a U) = 1 := by
    rw [dilate_ennreal ha, ← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul ha.le,
      ← measureReal_def, hal, ENNReal.ofReal_one]
  have hI' : MeasurableSet {z : ℝ × ℝ | z.2 ∈ resize a I z.1} :=
    ((measurable_fst.div_const a).prodMk (measurable_snd.div_const a)) hI
  have hs' : ∀ y, resize a I y ⊆ Ioo 0 a := fun y => scale_sub ha (hs (y/a))
  have hp' : IsProbabilityMeasure ((volume : Measure ℝ).restrict (dilation a U)) :=
    ⟨by rw [Measure.restrict_apply_univ, he]⟩
  have hprice : Low.areaPrice P (dilation a U) (resize a I) = a^2 * Narrow.area P U I :=
    (Low.areaPrice_eq_log_ratio P hs' hI').trans (Narrow.area_resize ha P U I)
  have hs'' : ∀ y, firstRows (resize a I) y ⊆ Ioo 0 a :=
    fun y => Ioo_subset_Ioo_right (firstHeight_mem ha.le (hs' y)).2
  have hprice' : Low.areaPrice P (dilation a U) (firstRows (resize a I)) =
      a^2 * Narrow.area P U (firstRows I) := by
    refine (Low.areaPrice_eq_log_ratio P hs''
      (firstRows_graph ha.le hs' hI')).trans ?_
    change Narrow.area P _ _ = _
    rw [Narrow.resize_first ha, Narrow.area_resize ha]
  obtain ⟨⟨η, hη, h⟩, hupp⟩ := ht hU' he ha.le (scale_sub ha hUs) ha.le hs' hI'
    (Narrow.finite_resize a hfin) hz
  have hlen : a^2 * volume.real U^2 = 1 := by rw [← mul_pow, hal, one_pow]
  constructor
  · refine ⟨η, hη, ?_⟩
    dsimp only [Low.planeBalance] at h
    rw [hprice, hprice', Narrow.bad_resize ha, Narrow.mass_resize ha, Narrow.T2_resize ha] at h
    apply nonneg_of_mul_nonneg_right _ (pow_pos ha 2)
    refine h.trans_eq ?_
    dsimp only [planeNet]
    linear_combination -(1-midShortH p z) * hlen
  · rw [hprice, Narrow.bad_resize ha, mul_pow, ← hlen, ← mul_add] at hupp
    exact le_of_mul_le_mul_left hupp (pow_pos ha 2)

end

section
open Function
variable {d m : ℕ} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

/-- Integrate the strict upper levels on this line only, not on a
probability space normalized by the line width. -/
theorem trace_depth (h : Narrow.badBase I ⊆ D) (k : Fin d) (x : Cell d m) :
    (∫ y in strip (line D k x), height (1/6) (traceRows I k x y)) =
      depth (Narrow.badBase I) (Narrow.secondHt I) k x := by
  have hi : Integrable (fun y => height (1/6) (traceRows I k x y))
      (volume.restrict (strip (line D k x))) :=
    scan_integrable (fun i => I (update x k i)) (line D k x) (height (1/6))
  have hn (y : ℝ) : 0 ≤ height (1/6) (traceRows I k x y) :=
    (height_at_bounds (d := 1/6) (by norm_num) _).1
  rw [hi.integral_eq_integral_meas_lt (.of_forall hn), depth]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    Narrow.trace_level h k x (mem_Ioi.mp ht).le

/-- The cutoff is selected after fixing the grid line. The two heights
and the bad width are the actual ones on that same line. -/
theorem plane_cell [NeZero m] (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w P p) (hp : 1 < p) (hz : 0 < z) (k : Fin d) (x : Cell d m) :
    (∃ η : ℝ, 0 ≤ η ∧
      0 ≤ (frac (line D k x))^2 - Narrow.area P (strip (line D k x)) (traceRows I k x) -
        midShortH p z * ((frac (line D k x))^2 -
          Narrow.area P (strip (line D k x)) (traceRows (subgraph (Narrow.firstHt I)) k x)) +
        D₀ w η p z * (frac (line (Narrow.badBase I) k x))^2 -
        H₂ w η p z * gridT2 p (Narrow.badBase I) (Narrow.secondHt I) k x +
        S w η p z * depth (Narrow.badBase I) (Narrow.secondHt I) k x) ∧
    Narrow.area P (strip (line D k x)) (traceRows I k x) ≤
      (frac (line D k x))^2 + (frac (line (Narrow.badBase I) k x))^2 := by
  have hsub := Narrow.bad_subset hd
  obtain ⟨⟨η, hη, h⟩, hu⟩ := plane_unscaled (I := traceRows I k x)
    (strip_measurable (line D k x)) (strip_sub _)
    (scan_sub (I := fun i => I (update x k i)) (fun i => hs _))
    (scan_graph (fun i => hi _)) (Narrow.trace_finite I k x) ht hp hz
  rw [strip_volume, Narrow.trace_bad hsub] at hu
  refine ⟨⟨η, hη, ?_⟩, hu⟩
  dsimp only [planeNet] at h
  rw [strip_volume, Narrow.trace_bad hsub, Narrow.trace_firstRows, Narrow.trace_T2 hp hsub,
    trace_depth hsub] at h
  exact h

end

end JointEntropy.Grid.Adaptive
