import JointEntropy.MinAxisPlaneDefs
import JointEntropy.MinAxisVisible

/-! A credit on a normalized row is used precisely in the region
z < min (1,y). The integrability hypothesis concerns the entire
positive half-line; only the z tile needs to have finite measure. -/

open MeasureTheory Set
namespace JointEntropy.Grid.MinAxis

variable {m : ℕ} {x : ℝ}

theorem swap {f : ℝ → ℝ} (hi : IntegrableOn f (Ioi 0)) (hx : 0 < x) (i : Fin m) :
    IntegrableOn (fun z => ∫ y in Ioi (0:ℝ), if z < min 1 y then f y else 0) (tile x i) ∧
    (∫ z in tile x i, ∫ y in Ioi (0:ℝ), if z < min 1 y then f y else 0) =
      ∫ y in Ioi (0:ℝ), visible x i y * f y := by
  let μ := (volume : Measure ℝ).restrict (tile x i)
  have : IsFiniteMeasure μ := by
    apply isFiniteMeasure_restrict.mpr
    rw [tile, dilate_ennreal (inv_pos.mpr hx)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne
  let g := fun z y : ℝ => if z < min 1 y then f y else 0
  have hg : Integrable (Function.uncurry g) (μ.prod (volume.restrict (Ioi 0))) := by
    have he : Function.uncurry g =
        {p : ℝ × ℝ | p.1 < min 1 p.2}.indicator (fun p => f p.2) := by
      funext p
      simp only [Function.uncurry, g, indicator_apply, mem_ofPred_eq]
    rw [he]
    exact (hi.integrable.comp_snd μ).indicator
      (measurableSet_lt measurable_fst (measurable_const.min measurable_snd))
  refine ⟨hg.integral_prod_left, (integral_integral_swap hg).trans ?_⟩
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  have he : (fun z => g z y) = (Iio (min 1 y)).indicator (fun _ => f y) := by
    funext z
    simp [g, indicator_apply]
  have hs : tile x i ∩ Iio (min 1 y) = tile x i ∩ Ioo 0 (min 1 y) := by
    ext z
    exact ⟨fun h => ⟨h.1,tile_sub hx i h.1,h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  dsimp only [μ]
  rw [he, setIntegral_indicator measurableSet_Iio, hs, setIntegral_const, smul_eq_mul, visible]

/-- The grid misses its boundary points, but its total rescaled length
is exactly 1/x. No endpoint convention is required of the integrand. -/
private theorem tile_cover [NeZero m] (hx : 0 < x) :
    (⋃ j : Fin m, tile x j) =ᵐ[volume] Ioo 0 (1/x) := by
  have he : (⋃ j : Fin m, tile x j) = stretch x (univ : Set (Fin m)) := by
    ext y
    simp [mem_stretch]
  have hs : (⋃ j : Fin m, tile x j) ⊆ Ioo 0 (1/x) := by
    rw [he]
    have hd := dilate_prefix (inv_pos.mpr hx) 1
    rw [mul_one] at hd
    rw [one_div, ← hd]
    exact fun _ h => strip_sub (univ : Set (Fin m)) h
  refine ae_eq_of_subset_of_measure_ge hs ?_
    (MeasurableSet.iUnion (tile_meas x)).nullMeasurableSet measure_Ioo_lt_top.ne
  rw [he]
  apply le_of_eq
  apply (measureReal_eq_measureReal_iff measure_Ioo_lt_top.ne (stretch_finite hx _)).mp
  rw [Real.volume_real_Ioo_of_le (by positivity), sub_zero, stretch_volume hx, nlen,
    frac, ncard_univ, Nat.card_fin, div_self (Nat.cast_ne_zero.mpr (NeZero.ne m))]

theorem split {f : ℝ → ℝ} [NeZero m] (hi : IntegrableOn f (Ioi 0)) (hx : 0 < x)
    (ho : ∀ y : ℝ, 1/x ≤ y → f y = 0) :
    (∫ y in Ioi (0:ℝ), f y) = ∑ j : Fin m, ∫ y in tile x j, f y := by
  have he : f = (Iio (1/x)).indicator f := by
    funext y
    by_cases hy : y < 1/x
    · exact (indicator_of_mem (show y ∈ Iio (1/x) from hy) f).symm
    · rw [indicator_of_notMem (show y ∉ Iio (1/x) from hy), ho y (not_lt.mp hy)]
  calc
    _ = ∫ y in Ioi (0:ℝ), (Iio (1/x)).indicator f y := congrArg (fun g => ∫ y in Ioi (0:ℝ), g y) he
    _ = ∫ y in Ioo 0 (1/x), f y := by rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    _ = _ := by
      rw [← setIntegral_congr_set (tile_cover (m:=m) hx)]
      exact integral_iUnion_fintype (tile_meas x) (fun _ _ h => tile_disjoint x h)
        (fun j => hi.mono_set (tile_sub hx j))

end JointEntropy.Grid.MinAxis
