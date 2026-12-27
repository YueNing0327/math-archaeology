import JointEntropy.FaceDefs
import JointEntropy.FaceFormula

/-!
# Affine parametrization of coordinate faces

Both orientations are parameterized by the upper face of the standard
cube. The product of the one-dimensional scaling factors is the same for
the integral and the area, so it cancels in the normalized average.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace Teichmuller

private lemma interval_map {l u a : ℝ} (h : l < u) (ha : |a| = (u-l)/2) :
    (volume.restrict (Ioo (-1:ℝ) 1)).map (fun x => (u+l)/2 + a*x) =
      ENNReal.ofReal |a⁻¹| • volume.restrict (Ioo l u) := by
  have ha0 : 0 < |a| := ha.symm ▸ half_pos (sub_pos.mpr h)
  have hp : (fun x => (u+l)/2 + a*x) ⁻¹' Ioo l u = Ioo (-1:ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Ioo]
    have hiff : |a*x| < |a| ↔ |x| < 1 := by
      rw [abs_mul]
      simpa only [mul_one] using
        (mul_lt_mul_iff_right₀ ha0 (b := |x|) (c := 1))
    rw [← abs_lt, ← hiff, abs_lt, ha]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have hm : Measurable (fun x : ℝ => (u+l)/2 + x) := by fun_prop
  have hs : Measurable (fun x : ℝ => a*x) := by fun_prop
  have heq : (fun x => (u+l)/2 + a*x) = (fun x => (u+l)/2 + x) ∘ (fun x => a*x) := rfl
  rw [← hp, heq, ← Measure.restrict_map (hm.comp hs) measurableSet_Ioo,
    ← Measure.map_map hm hs, Real.map_volume_mul_left (abs_pos.mp ha0),
    Measure.map_smul _ hm.aemeasurable, map_add_left_eq_self, Measure.restrict_smul]

variable {n : ℕ} {l u : Point n}

private lemma face_map {a : Point n} (h : ∀ j, l j < u j)
    (ha : ∀ j, |a j| = (u j - l j)/2) (i : Fin n) :
    ∃ C : ℝ≥0∞, (boxFace (-1) 1 i 1).map
      (fun x j => (u j + l j)/2 + a j * x j) =
      C • boxFace l u i ((u i + l i)/2 + a i) := by
  let g (j : Fin n) (r : ℝ) := (u j + l j)/2 + a j*r
  let w (j : Fin n) := if j = i then (1 : ℝ≥0∞) else ENNReal.ofReal |(a j)⁻¹|
  let μ := Function.update (side (-1 : Point n) 1) i (Measure.dirac 1)
  let ν := Function.update (side l u) i (Measure.dirac ((u i + l i)/2 + a i))
  have hmap (j : Fin n) : (μ j).map (g j) = w j • ν j := by
    by_cases hj : j = i
    · subst j
      simp [μ, ν, w, g, Measure.map_dirac]
    · simp only [μ, ν, w, Function.update_of_ne hj, ite_eq_right hj]
      exact interval_map (h j) (ha j)
  refine ⟨∏ j, w j, ?_⟩
  change (Measure.pi μ).map (fun x j => g j (x j)) = _ • Measure.pi ν
  have hgm (j : Fin n) : Measurable (g j) := by unfold g; fun_prop
  rw [Measure.pi_map_pi (μ := μ) (f := g) (fun j => (hgm j).aemeasurable)]
  refine Measure.pi_eq fun s _ => ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hmap, smul_apply, smul_eq_mul]

private lemma face_avg_map {a : Point n} (h : ∀ j, l j < u j)
    (ha : ∀ j, |a j| = (u j - l j)/2) (i : Fin n)
    {f : Point n → ℝ} (hf : Continuous f) :
    faceAvg l u i ((u i+l i)/2 + a i) f =
      faceAvg (-1) 1 i 1 (fun x => f (fun j => (u j+l j)/2 + a j*x j)) := by
  let g (x : Point n) (j : Fin n) := (u j + l j)/2 + a j*x j
  have hg : Measurable g := by unfold g; fun_prop
  obtain ⟨C, hmap⟩ := face_map h ha i
  have hmass := map_measureReal_apply (μ := boxFace (-1) 1 i 1) hg MeasurableSet.univ
  have hval := integral_map (μ := boxFace (-1) 1 i 1) hg.aemeasurable hf.aestronglyMeasurable
  unfold g at hval hmass
  rw [hmap, measureReal_ennreal_smul_apply, preimage_univ] at hmass
  rw [hmap, integral_smul_measure, smul_eq_mul] at hval
  unfold faceAvg
  have hstd : ∀ j : Fin n, (-1 : Point n) j < (1 : Point n) j := by
    intro j
    change (-1:ℝ) < 1
    norm_num
  rw [div_eq_div_iff (boxFace_real_pos h i _).ne' (boxFace_real_pos hstd i 1).ne',
    ← hval, ← hmass]
  ring

/-- Simultaneous upper and lower face formula. The common parameter x has
the law of the upper face of the centered unit box in both averages. -/
theorem faceAvg_affine (h : ∀ i, l i < u i) (i : Fin n) {f : Point n → ℝ}
    (hf : Continuous f) :
    let s := fun j => (u j - l j)/2
    let m := fun j => (u j + l j)/2
    faceAvg l u i (u i) f = faceAvg (-1) 1 i 1 (fun x => f (fun j => m j + s j*x j)) ∧
    faceAvg l u i (l i) f = faceAvg (-1) 1 i 1 (fun x => f (fun j => m j - s j*x j)) := by
  intro s m
  have hs (j : Fin n) : |s j| = (u j - l j)/2 :=
    abs_of_pos (half_pos (sub_pos.mpr (h j)))
  constructor
  · have hu := face_avg_map h hs i hf
    rw [show (u i+l i)/2 + s i = u i by unfold s; ring] at hu
    exact hu
  · have hl := face_avg_map (a := fun j => -s j) h (fun j => (abs_neg _).trans (hs j)) i hf
    rw [show (u i+l i)/2 + -s i = l i by unfold s; ring] at hl
    simpa only [m, neg_mul, sub_eq_add_neg] using hl

end Teichmuller
end
