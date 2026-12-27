import JointEntropy.FaceDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A coordinate marginal of a normalized box face is uniform on that
side interval. The fixed coordinate may be any real number. -/
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ} {l u : Point n} {i j : Fin n}

theorem faceAvg_one (h : ∀ k, l k < u k) (hij : i ≠ j) (t : ℝ)
    (g : ℝ → ℝ) (hg : Continuous g) :
    faceAvg l u i t (fun x => g (x j)) =
      (∫ r in (l j)..(u j), g r) / (u j - l j) := by
  let μ := boxFace l u i t
  let c := ∏ k ∈ Finset.univ.erase j, (update (side l u) i (Measure.dirac t) k) univ
  have hm : Measurable (eval j : Point n → ℝ) := measurable_pi_apply j
  have hmap : μ.map (eval j) = c • side l u j := by
    unfold μ boxFace
    rw [Measure.pi_map_eval, Function.update_of_ne hij.symm]
  have hmass : μ.real univ = c.toReal * (u j - l j) := by
    have he : (μ.map (eval j)).real univ = μ.real univ := by
      rw [measureReal_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ]
      rfl
    rw [← he, hmap, measureReal_ennreal_smul_apply, side, measureReal_restrict_apply_univ,
      measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (h j).le)]
  have hc : c.toReal ≠ 0 := by
    have hpos : μ univ ≠ 0 := by
      rw [show μ = boxFace l u i t from rfl, boxFace_univ]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => (ENNReal.ofReal_pos.mpr (sub_pos.mpr (h k))).ne'
    have hn := (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hpos
    rw [hmass] at hn
    exact left_ne_zero_of_mul hn
  change (∫ x, g (eval j x) ∂μ) / μ.real univ = _
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, hmap, integral_smul_measure,
    smul_eq_mul, hmass, mul_div_mul_left _ _ hc, side, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    intervalIntegral.integral_of_le (h j).le]

theorem faceAvg_two (h : ∀ k, l k < u k) (hij : i ≠ j) (t : ℝ)
    (g : ℝ → ℝ → ℝ) (hg : Continuous (g t)) :
    faceAvg l u i t (fun x => g (x i) (x j)) =
      (∫ r in (l j)..(u j), g t r) / (u j - l j) := by
  rw [← faceAvg_one h hij t (g t) hg]
  unfold faceAvg
  apply congrArg (fun a : ℝ => a / (boxFace l u i t).real univ)
  apply integral_congr_ae
  filter_upwards [boxFace_ae_eq l u i t] with x hx
  simp only [hx]

end Teichmuller
