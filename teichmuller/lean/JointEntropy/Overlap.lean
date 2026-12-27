import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Averaging a two-row displacement estimate without assuming the column inequality.
The two probability measures below are the *conditional* laws of the rows.
The column measure need not be finite. -/

noncomputable section
open MeasureTheory Function

namespace JointEntropy

variable {X Y Z : Type*} [MeasurableSpace Y]

/-- Column occupancy for a family of rows under the row law ν. -/
def occ (ν : Measure Y) (f : Y → X → ℝ) (x : X) : ℝ := ∫ y, f y x ∂ν

/-- The bound holds even at exceptional columns, where a nonintegrable
section has Bochner integral zero. All integral identities below use Fubini
and hence genuinely integrable sections almost everywhere. -/
theorem occ_mem_all {ν : Measure Y} [IsProbabilityMeasure ν] {f : Y → X → ℝ}
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    occ ν f x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold occ
  refine ⟨integral_nonneg (fun y => (hf01 y x).1), ?_⟩
  by_cases h : Integrable (fun y => f y x) ν
  · simpa using integral_mono h (integrable_const (μ := ν) (1 : ℝ)) (fun y => (hf01 y x).2)
  · simp [integral_undef h]

variable [MeasurableSpace X] [MeasurableSpace Z]
  {μ : Measure X} [SigmaFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν]
  {η : Measure Z} [IsProbabilityMeasure η]
  {f : Y → X → ℝ} {g : Z → X → ℝ} {v : Y → ℝ} {w : Z → ℝ} {a d ρ : ℝ}

theorem occ_integrable (hf : Integrable (uncurry f) (ν.prod μ)) :
    Integrable (occ ν f) μ :=
  hf.integral_prod_right

omit [SigmaFinite μ] in
theorem occ_mem (_hf : Integrable (uncurry f) (ν.prod μ))
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂μ, occ ν f x ∈ Set.Icc (0 : ℝ) 1 :=
  Filter.Eventually.of_forall (occ_mem_all hf01)

/-- For two indicators, this charges the two directed set differences. -/
def diffCost (a d u s : ℝ) : ℝ := a * (u * (1 - s)) + d * (s * (1 - u))

theorem diffCost_comm (a d u s : ℝ) : diffCost a d u s = diffCost d a s u :=
  add_comm _ _

omit [SigmaFinite μ] in
theorem gap_integrable {u s : X → ℝ}
    (hu : Integrable u μ) (hs : Integrable s μ)
    (hs01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => u x * (1 - s x)) μ := by
  refine hu.mul_bdd (c := 1) (aestronglyMeasurable_const.sub hs.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hs01 x).2)]
  exact sub_le_self _ (hs01 x).1

omit [SigmaFinite μ] in
theorem diffCost_integrable {u s : X → ℝ}
    (hu : Integrable u μ) (hs : Integrable s μ)
    (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (hs01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => diffCost a d (u x) (s x)) μ :=
  ((gap_integrable hu hs hs01).const_mul a).add ((gap_integrable hs hu hu01).const_mul d)

private theorem diffCost_prod {s : X → ℝ}
    (hf : Integrable (uncurry f) (ν.prod μ)) (hs : Integrable s μ)
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1)
    (hs01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (uncurry (fun y x => diffCost a d (f y x) (s x))) (ν.prod μ) :=
  diffCost_integrable hf (hs.comp_snd ν) (fun p => hf01 p.1 p.2) (fun p => hs01 p.2)

/-- A fixed comparison row can be tested before or after averaging. -/
private theorem avg_diffCost {s : X → ℝ}
    (hf : Integrable (uncurry f) (ν.prod μ)) (hs : Integrable s μ)
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1)
    (hs01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y, ∫ x, diffCost a d (f y x) (s x) ∂μ ∂ν) =
      ∫ x, diffCost a d (occ ν f x) (s x) ∂μ := by
  rw [integral_integral_swap (diffCost_prod hf hs hf01 hs01)]
  apply integral_congr_ae
  filter_upwards [hf.prod_left_ae] with x hx
  change Integrable (fun y => f y x) ν at hx
  unfold diffCost occ
  have hsub : Integrable (fun y => 1 - f y x) ν := (integrable_const (μ := ν) (1 : ℝ)).sub hx
  rw [integral_add ((hx.mul_const (1 - s x)).const_mul a)
      ((hsub.const_mul (s x)).const_mul d),
      integral_const_mul, integral_mul_const, integral_const_mul,
      integral_const_mul, integral_sub (integrable_const _) hx]
  simp

/-- Independent averaging over two row laws. Both differences are tested on
the very same pair of rows. This also works with different row potentials. -/
theorem overlap_pair (hf : Integrable (uncurry f) (ν.prod μ))
    (hg : Integrable (uncurry g) (η.prod μ))
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1)
    (hg01 : ∀ z x, g z x ∈ Set.Icc (0 : ℝ) 1)
    (hv : Integrable v ν) (hw : Integrable w η)
    (hgeo : ∀ᵐ y ∂ν, ∀ᵐ z ∂η, v y - w z ≤ ∫ x, diffCost a d (f y x) (g z x) ∂μ) :
    (∫ y, v y ∂ν) - (∫ z, w z ∂η) ≤ ∫ x, diffCost a d (occ ν f x) (occ η g x) ∂μ := by
  have hG : Integrable (occ η g) μ := occ_integrable hg
  have hG01 : ∀ x, occ η g x ∈ Set.Icc (0 : ℝ) 1 := occ_mem_all hg01
  have hrow : ∀ᵐ y ∂ν, v y - (∫ z, w z ∂η) ≤ ∫ x, diffCost a d (f y x) (occ η g x) ∂μ := by
    filter_upwards [hf.prod_right_ae, hgeo] with y hy hcond
    change Integrable (f y) μ at hy
    simp_rw [diffCost_comm a d] at hcond ⊢
    rw [← avg_diffCost hg hy hg01 (hf01 y)]
    have hi := integral_mono_ae ((integrable_const (v y)).sub hw)
      (diffCost_prod (a := d) (d := a) hg hy hg01 (hf01 y)).integral_prod_left hcond
    simpa [integral_sub (integrable_const _) hw, Pi.sub_def] using hi
  rw [← avg_diffCost hf hG hf01 hG01]
  have hi := integral_mono_ae (hv.sub (integrable_const (∫ z, w z ∂η)))
    (diffCost_prod (a := a) (d := d) hf hG hf01 hG01).integral_prod_left hrow
  simpa [integral_sub hv (integrable_const _), Pi.sub_def] using hi

/-- joint.md §3: the bad-row mean displacement is covered by the two
differences of occupancy. Use this only when the good-row law exists. -/
theorem overlap (hf : Integrable (uncurry f) (ν.prod μ))
    (hg : Integrable (uncurry g) (η.prod μ))
    (hf01 : ∀ y x, f y x ∈ Set.Icc (0 : ℝ) 1)
    (hg01 : ∀ z x, g z x ∈ Set.Icc (0 : ℝ) 1)
    (hv : Integrable v ν)
    (hgeo : ∀ᵐ y ∂ν, ∀ᵐ z ∂η, v y ≤
      ∫ x, (f y x * (1 - g z x) / 2 + ρ * g z x * (1 - f y x)) ∂μ) :
    (∫ y, v y ∂ν) ≤ ∫ x, ((1 - occ η g x) * occ ν f x / 2 +
      ρ * occ η g x * (1 - occ ν f x)) ∂μ := by
  have heq (u s : ℝ) : diffCost (1/2) ρ u s = u * (1 - s) / 2 + ρ * s * (1 - u) := by
    unfold diffCost; ring
  have h := overlap_pair (a := 1/2) (d := ρ) hf hg hf01 hg01 hv
    (integrable_const (μ := η) (0 : ℝ)) (by simpa only [heq, sub_zero] using hgeo)
  simp only [integral_zero, sub_zero, heq] at h
  simp_rw [mul_comm (1 - occ η g _) (occ ν f _)]
  exact h

end JointEntropy
