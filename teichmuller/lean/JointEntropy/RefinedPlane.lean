import JointEntropy.RefinedScale
import JointEntropy.HexHeight

/-! Apply the refined sheet test on a normalized line and transport its
particular witnesses η and K back to the physical line. Neither witness
is selected before the line and the parameter z have been fixed. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace JointEntropy.Grid.Refined
open JointEntropy.Grid.Adaptive (Plan D₀ S depth)
variable {w : Plan} {p z : ℝ}

section
variable {U : Set ℝ} {I : ℝ → Set ℝ}

def planeNet (w : Plan) (η : ℝ) (p z : ℝ) (K : ℝ → ℝ) (U : Set ℝ) (I : ℝ → Set ℝ) :=
  let l := volume.real U
  let b := Six.badWidth U I
  let v := fun y => height 0.157 (I y)
  l^2-Six.area U I - midShortH p z * (l^2-Six.area U (firstRowsAt 0.157 I)) +
    D₀ w η p z*b^2 - lossRate w p z * rawCharge K b (volume.restrict U) v +
    S w η p z*(∫ y in U, v y)

private theorem scale_sub {a : ℝ} (ha : 0 < a) (h : U ⊆ Ioo 0 1) :
    dilation a U ⊆ Ioo 0 a := by
  intro y hy
  have ht := h (show y/a ∈ U from hy)
  exact ⟨(div_pos_iff_of_pos_right ha).mp ht.1, (div_lt_one ha).mp ht.2⟩


private theorem initial_graph {R : ℝ} (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ firstRowsAt 0.157 I z.1} := by
  have hl : Measurable (fun y => volume.real (I y)) :=
    (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have he := row_height hR hs hI (by norm_num : (0:ℝ) ≤ 0.157)
  have hr : 0 ≤ rate 0.157 :=
    div_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hm : Measurable (fun y => firstHeightAt 0.157 (I y)) := by
    simp_rw [firstHeightAt, he]
    exact hl.sub (initialHeight_measurable hr (rows_measurable hI) (fun y => rowIndicator_mem (I y)))
  exact (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter
    (measurableSet_lt measurable_snd (hm.comp measurable_fst))

private theorem initial_sub {R : ℝ} (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R) :
    ∀ y, firstRowsAt 0.157 I y ⊆ Ioo 0 R := by
  intro y
  refine Ioo_subset_Ioo_right ((sub_le_self _ (Hex.height_bounds (I y)).1).trans ?_)
  exact (measureReal_mono (hs y) measure_Ioo_lt_top.ne).trans_eq
    (by rw [Real.volume_real_Ioo, sub_zero, max_eq_left hR])

/-- Only positivity of the uncorrected lengths is reused from the common
sheet lemma. Both logarithmic prices use the actual 0.157 displacement. -/
theorem areaPrice_eq {R : ℝ} [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    Hex.areaPrice U I = Six.area U I := by
  have hpos (A : Set ℝ) (h : 0 < correctedLength A) : 0 < correctedLengthAt 0.157 A := by
    unfold correctedLength at h
    exact mul_pos ((mul_pos_iff_of_pos_right (Real.exp_pos _)).mp h) (Real.exp_pos _)
  apply integral_congr_ae
  filter_upwards [correctedLength_pos_on_sheet (D := U) hs hI] with z hz
  rw [Real.log_div (hpos _ hz.2).ne' (hpos _ hz.1).ne', Hex.crossCost,
    Hex.verticalCost, Hex.verticalCost, neg_sub_neg]

/-- In the null-line case we must still produce a legal cutoff and
majorant. At η = 0 the fitting interval is the singleton {0}. -/
private theorem fits_empty (w : Plan) (hp : 1 < p) (z : ℝ) :
    Fits p (capAt w 0 p z) (fun _ => 0) := by
  have hp' := zero_lt_one.trans hp
  rw [capAt, zero_mul, Real.zero_rpow hp'.ne', div_zero]
  refine ⟨continuous_const, rfl, fun u _ y hy => ?_⟩
  rw [le_antisymm hy.2 hy.1, zero_mul, sub_self, mul_zero]

theorem plane_unscaled
    (hU : MeasurableSet U) (hUs : U ⊆ Ioo 0 1)
    (hs : ∀ y, I y ⊆ Ioo 0 1)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hfin : (Set.range I).Finite)
    (ht : SheetTest w p) (hp : 1 < p) (hz : 0 < z) :
    (∃ (η : ℝ) (K : ℝ → ℝ), 0 ≤ η ∧ Fits p (capAt w η p z) K ∧
      0 ≤ planeNet w η p z K U I) ∧
    Six.area U I ≤ (volume.real U)^2 + (Six.badWidth U I)^2 := by
  by_cases hu : volume U = 0
  · refine ⟨⟨0, fun _ => 0, le_rfl, fits_empty w hp z, ?_⟩, ?_⟩ <;>
      simp [planeNet,area_vanish hu,Six.badWidth, Measure.restrict_eq_zero.mpr hu,
        measureReal_def,hu,rawCharge]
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
  have hprice : Hex.areaPrice (dilation a U) (resize a I) = a^2 * Six.area U I :=
    (areaPrice_eq hs' hI').trans (area_resize ha U I)
  have hs'' : ∀ y, firstRowsAt 0.157 (resize a I) y ⊆ Ioo 0 a :=
    initial_sub ha.le hs'
  have hprice' : Hex.areaPrice (dilation a U) (firstRowsAt 0.157 (resize a I)) =
      a^2 * Six.area U (firstRowsAt 0.157 I) := by
    refine (areaPrice_eq hs'' (initial_graph ha.le hs' hI')).trans ?_
    rw [resize_first ha, area_resize ha]
  obtain ⟨⟨η, K, hη, hK, h⟩, hupp⟩ := ht hU' he ha.le (scale_sub ha hUs) ha.le hs' hI'
    (Narrow.finite_resize a hfin) hz
  have hlen : a^2 * volume.real U^2 = 1 := by rw [← mul_pow, hal, one_pow]
  constructor
  · refine ⟨η, K, hη, hK, ?_⟩
    dsimp only [planeBalance] at h
    rw [hprice, hprice', bad_resize ha, mass_resize ha, charge_resize ha] at h
    apply nonneg_of_mul_nonneg_right _ (pow_pos ha 2)
    refine h.trans_eq ?_
    dsimp only [planeNet]
    linear_combination -(1-midShortH p z) * hlen
  · rw [hprice, bad_resize ha, mul_pow, ← hlen, ← mul_add] at hupp
    exact le_of_mul_le_mul_left hupp (pow_pos ha 2)

end

section
open Function
variable {d m : ℕ} {I : Cell d m → Set ℝ} {D : Set (Cell d m)}

theorem trace_charge (h : Six.badBase I ⊆ D) (k : Fin d) (x : Cell d m) (K : ℝ → ℝ) :
    rawCharge K (frac (line (Six.badBase I) k x)) (volume.restrict (strip (line D k x)))
      (fun y => height 0.157 (traceRows I k x y)) =
      gridCharge K (Six.badBase I) (Six.secondHt I) k x := by
  unfold rawCharge gridCharge
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [Six.trace_level h k x (mem_Ioi.mp ht).le]

/-- The cutoff is selected after fixing the grid line. The two heights
and the bad width are the actual ones on that same line. -/
theorem plane_cell [NeZero m] (hd : ∀ x, x ∈ D ↔ 0 < rowLength I x)
    (hi : ∀ x, MeasurableSet (I x)) (hs : ∀ x, I x ⊆ Ioo 0 1)
    (ht : SheetTest w p) (hp : 1 < p) (hz : 0 < z) (k : Fin d) (x : Cell d m) :
    (∃ (η : ℝ) (K : ℝ → ℝ), 0 ≤ η ∧ Fits p (capAt w η p z) K ∧
      0 ≤ (frac (line D k x))^2 - Six.area (strip (line D k x)) (traceRows I k x) -
        midShortH p z * ((frac (line D k x))^2 -
          Six.area (strip (line D k x)) (traceRows (subgraph (Six.firstHt I)) k x)) +
        D₀ w η p z * (frac (line (Six.badBase I) k x))^2 -
        lossRate w p z * gridCharge K (Six.badBase I) (Six.secondHt I) k x +
        S w η p z * depth (Six.badBase I) (Six.secondHt I) k x) ∧
    Six.area (strip (line D k x)) (traceRows I k x) ≤
      (frac (line D k x))^2 + (frac (line (Six.badBase I) k x))^2 := by
  have hsub := Six.bad_subset hd
  obtain ⟨⟨η, K, hη, hK, h⟩, hu⟩ := plane_unscaled (I := traceRows I k x)
    (strip_measurable (line D k x)) (strip_sub _)
    (scan_sub (I := fun i => I (update x k i)) (fun i => hs _))
    (scan_graph (fun i => hi _)) (Six.trace_finite I k x) ht hp hz
  rw [strip_volume, Six.trace_bad hsub] at hu
  refine ⟨⟨η, K, hη, hK, ?_⟩, hu⟩
  dsimp only [planeNet] at h
  rw [strip_volume, Six.trace_bad hsub, Six.trace_firstRows, trace_charge hsub,
    Six.trace_depth hsub] at h
  exact h

end

end JointEntropy.Grid.Refined
