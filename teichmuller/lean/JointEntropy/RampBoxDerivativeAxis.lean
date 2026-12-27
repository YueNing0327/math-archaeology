import JointEntropy.RampDefs

/-! Inside a grid segment only its own clipped interval has a moving endpoint. -/

open MeasureTheory Set Function
open scoped Topology
namespace JointEntropy.Grid.Ramp

/-- Differentiate the integral on one clipped coordinate. For a distinct
cell the clipped set itself, not just its measure, is locally constant. -/
theorem span_integral_deriv {m : ℕ} {i : Fin m} {t : ℝ} (j : Fin m)
    (h : t ∈ segment i) {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (fun s : ℝ => ∫ y in span j s, g y) (if j = i then g t else 0) t := by
  have hn : segment i ∈ 𝓝 t := Ioo_mem_nhds h.1 h.2
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    refine (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable ((i.val:ℝ)/m) t) (hg.stronglyMeasurableAtFilter _ _)
      hg.continuousAt).congr_of_eventuallyEq ?_
    filter_upwards [hn] with s hs
    rw [span, segment, Ioo_inter_Ioo, max_eq_left (by positivity), min_eq_right hs.2.le,
      intervalIntegral.integral_of_le hs.1.le, integral_Ioc_eq_integral_Ioo]
  · rw [ite_eq_right hji]
    refine (hasDerivAt_const t (∫ y in span j t, g y)).congr_of_eventuallyEq ?_
    filter_upwards [hn] with s hs
    have heq : span j s = span j t := by
      ext x
      constructor
      · rintro ⟨hx, hx0, hxs⟩
        refine ⟨hx, hx0, lt_of_not_ge fun htx => ?_⟩
        exact Set.disjoint_left.mp (segment_disjoint hji) hx
          ⟨h.1.trans_le htx, hxs.trans hs.2⟩
      · rintro ⟨hx, hx0, hxt⟩
        refine ⟨hx, hx0, lt_of_not_ge fun hsx => ?_⟩
        exact Set.disjoint_left.mp (segment_disjoint hji) hx
          ⟨hs.1.trans_le hsx, hxt.trans h.2⟩
    rw [heq]

end JointEntropy.Grid.Ramp
