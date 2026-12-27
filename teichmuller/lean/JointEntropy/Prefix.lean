import JointEntropy.Overlap
import Mathlib.Tactic.FieldSimp

/-! From the infimum over a common family of candidate prefixes to the
two-row inequality used in joint.md §3 and lower-second.md §1. No minimizer
or measurable selection of minimizers is needed. -/

noncomputable section
open MeasureTheory

namespace JointEntropy

variable {X I : Type*} [MeasurableSpace X]

/-- Unnormalized infimum of directed mismatch costs (paths.md §1). -/
def prefixDelta (μ : Measure X) (c d : ℝ) (k : I → X → ℝ) (u : X → ℝ) : ℝ :=
  ⨅ i, ∫ x, diffCost c d (u x) (k i x) ∂μ

/-- Height of a row using the common candidate family `k`. -/
def prefixHeight (μ : Measure X) (ρ : ℝ) (k : I → X → ℝ) (u : X → ℝ) : ℝ :=
  ⨅ i, ∫ x, diffCost (1/2) ρ (u x) (k i x) ∂μ

theorem prefixDelta_div (μ : Measure X) (k : I → X → ℝ) (u : X → ℝ)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    prefixDelta μ c d k u / (2 * c) = prefixHeight μ (d / (2 * c)) k u := by
  unfold prefixDelta prefixHeight
  rw [div_eq_mul_inv, Real.iInf_mul_of_nonneg (inv_nonneg.mpr (by positivity))]
  apply iInf_congr
  intro i
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  unfold diffCost
  field_simp

variable {μ : Measure X} {k : I → X → ℝ} {u s : X → ℝ} {ρ : ℝ}

private theorem diffCost_nonneg {u s : ℝ} (hρ : 0 ≤ ρ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ diffCost (1/2) ρ u s :=
  add_nonneg (mul_nonneg (by norm_num) (mul_nonneg hu.1 (sub_nonneg.mpr hs.2)))
    (mul_nonneg hρ (mul_nonneg hs.1 (sub_nonneg.mpr hu.2)))

/-- The pointwise triangle bound even admits fractional occupancies. -/
private theorem directed_triangle {u s t : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    u * (1 - t) ≤ u * (1 - s) + s * (1 - t) := by
  rw [← sub_nonneg, show u * (1 - s) + s * (1 - t) - u * (1 - t) =
    u * (1 - s) * t + (1 - u) * s * (1 - t) by ring]
  exact add_nonneg (mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hs.2)) ht.1)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hs.1) (sub_nonneg.mpr ht.2))

theorem diffCost_triangle {u s t : ℝ} (hρ : 0 ≤ ρ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    diffCost (1/2) ρ u t ≤ diffCost (1/2) ρ u s + diffCost (1/2) ρ s t := by
  unfold diffCost
  refine (add_le_add (mul_le_mul_of_nonneg_left (directed_triangle hu hs ht)
      (by norm_num : (0 : ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left (directed_triangle ht hs hu) hρ)).trans_eq ?_
  ring

theorem prefixHeight_le (hρ : 0 ≤ ρ) (hk01 : ∀ i x, k i x ∈ Set.Icc (0 : ℝ) 1)
    (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    prefixHeight μ ρ k u ≤ ∫ x, diffCost (1/2) ρ (u x) (k i x) ∂μ := by
  refine ciInf_le ⟨0, ?_⟩ i
  rintro _ ⟨j, rfl⟩
  exact integral_nonneg fun x => diffCost_nonneg hρ (hu01 x) (hk01 j x)

variable [Nonempty I]

theorem prefixHeight_nonneg (hρ : 0 ≤ ρ) (hk01 : ∀ i x, k i x ∈ Set.Icc (0 : ℝ) 1)
    (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ prefixHeight μ ρ k u :=
  le_ciInf fun i => integral_nonneg fun x => diffCost_nonneg hρ (hu01 x) (hk01 i x)

theorem prefixHeight_self (hρ : 0 ≤ ρ) (hk01 : ∀ i x, k i x ∈ Set.Icc (0 : ℝ) 1)
    (i : I) (hi : ∀ x, k i x = 0 ∨ k i x = 1) : prefixHeight μ ρ k (k i) = 0 := by
  apply le_antisymm _ (prefixHeight_nonneg hρ hk01 (hk01 i))
  refine (prefixHeight_le hρ hk01 (hk01 i) i).trans_eq ?_
  rw [← integral_zero X ℝ]
  apply integral_congr_ae
  filter_upwards with x
  rcases hi x with h | h <;> simp [diffCost, h]

/-- Compare against *every* candidate for row `s`, then take the infimum. -/
theorem prefixHeight_sub_le (hρ : 0 ≤ ρ) (hk : ∀ i, Integrable (k i) μ)
    (hk01 : ∀ i x, k i x ∈ Set.Icc (0 : ℝ) 1) (hu : Integrable u μ)
    (hs : Integrable s μ) (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (hs01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1) :
    prefixHeight μ ρ k u - prefixHeight μ ρ k s ≤
      ∫ x, diffCost (1/2) ρ (u x) (s x) ∂μ := by
  rw [sub_le_comm]
  refine le_ciInf fun i => ?_
  rw [sub_le_iff_le_add]
  refine (prefixHeight_le hρ hk01 hu01 i).trans ?_
  have h₁ := diffCost_integrable (a := 1/2) (d := ρ) hu hs hu01 hs01
  have h₂ := diffCost_integrable (a := 1/2) (d := ρ) hs (hk i) hs01 (hk01 i)
  rw [add_comm, ← integral_add h₁ h₂]
  exact integral_mono (diffCost_integrable hu (hk i) hu01 (hk01 i)) (h₁.add h₂)
    fun x => diffCost_triangle hρ (hu01 x) (hs01 x) (hk01 i x)

theorem prefixHeight_sub_le' (hρ : 0 ≤ ρ) (hk : ∀ i, Integrable (k i) μ)
    (hk01 : ∀ i x, k i x ∈ Set.Icc (0 : ℝ) 1) (hu : Integrable u μ)
    (hs : Integrable s μ) (hu01 : ∀ x, u x ∈ Set.Icc (0 : ℝ) 1)
    (hs01 : ∀ x, s x ∈ Set.Icc (0 : ℝ) 1) :
    prefixHeight μ ρ k u - prefixHeight μ ρ k s ≤
      ∫ x, (u x * (1 - s x) / 2 + ρ * s x * (1 - u x)) ∂μ := by
  refine (prefixHeight_sub_le hρ hk hk01 hu hs hu01 hs01).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  unfold diffCost
  ring

section Sets

open Set
open scoped ENNReal

/-- Occupancy of an actual measurable row. -/
def rowIndicator (A : Set X) : X → ℝ := A.indicator (fun _ => (1 : ℝ))

omit [MeasurableSpace X] in
theorem rowIndicator_binary (A : Set X) (x : X) :
    rowIndicator A x = 0 ∨ rowIndicator A x = 1 := by
  by_cases hx : x ∈ A <;> simp [rowIndicator, hx]

omit [MeasurableSpace X] in
theorem rowIndicator_mem (A : Set X) (x : X) :
    rowIndicator A x ∈ Icc (0 : ℝ) 1 := by
  rcases rowIndicator_binary A x with h | h <;> simp [h]

theorem rowIndicator_integrable {A : Set X} (hA : MeasurableSet A) (hfin : μ A ≠ ∞) :
    Integrable (rowIndicator A) μ :=
  (integrable_indicator_iff hA).mpr (integrableOn_const hfin)

omit [MeasurableSpace X] in
private theorem rowIndicator_diff (A B : Set X) (x : X) :
    rowIndicator A x * (1 - rowIndicator B x) = rowIndicator (A \ B) x := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [rowIndicator, ha, hb]

private theorem integral_rowIndicator {A : Set X} (hA : MeasurableSet A) :
    (∫ x, rowIndicator A x ∂μ) = μ.real A := by
  simp [rowIndicator, integral_indicator hA]

/-- Actual lengths of the two differences, not a surrogate for the row distance. -/
theorem integral_diffCost_indicator {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (ha : μ A ≠ ∞) (hb : μ B ≠ ∞) (c d : ℝ) :
    (∫ x, diffCost c d (rowIndicator A x) (rowIndicator B x) ∂μ) =
      c * μ.real (A \ B) + d * μ.real (B \ A) := by
  have h₁ := rowIndicator_integrable (hA.diff hB)
    (measure_ne_top_of_subset sdiff_subset ha)
  have h₂ := rowIndicator_integrable (hB.diff hA)
    (measure_ne_top_of_subset sdiff_subset hb)
  simp_rw [diffCost, rowIndicator_diff]
  rw [integral_add (h₁.const_mul c) (h₂.const_mul d),
    integral_const_mul, integral_const_mul, integral_rowIndicator (hA.diff hB),
    integral_rowIndicator (hB.diff hA)]

/-- The initial intervals in paths.md §1. -/
def initialRow (i : Ici (0 : ℝ)) : ℝ → ℝ := rowIndicator (Ioo 0 i.val)

theorem initialRow_mem (i : Ici (0 : ℝ)) (x : ℝ) :
    initialRow i x ∈ Icc (0 : ℝ) 1 := rowIndicator_mem _ _

theorem initialRow_integrable (i : Ici (0 : ℝ)) :
    Integrable (initialRow i) volume :=
  rowIndicator_integrable measurableSet_Ioo measure_Ioo_lt_top.ne

/-- The exact normalization of the length formula for a measurable finite row.
The infimum runs over every nonnegative real endpoint, including zero. -/
theorem displacement_div_eq_prefixHeight {A : Set ℝ}
    (hA : MeasurableSet A) (ha : volume A ≠ ∞) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    (⨅ i : Ici (0 : ℝ), c * volume.real (A \ Ioo 0 i.val) +
      d * volume.real (Ioo 0 i.val \ A)) / (2 * c) =
      prefixHeight volume (d / (2 * c)) initialRow (rowIndicator A) := by
  rw [← prefixDelta_div volume initialRow (rowIndicator A) hc d]
  apply congrArg (fun t : ℝ => t / (2 * c))
  apply iInf_congr
  intro i
  exact (integral_diffCost_indicator hA measurableSet_Ioo ha measure_Ioo_lt_top.ne c d).symm

end Sets
end JointEntropy
