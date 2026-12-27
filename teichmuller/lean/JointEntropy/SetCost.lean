import Mathlib.MeasureTheory.Measure.Real
import JointEntropy.Cost
import JointEntropy.Numeric

/-!
Transfer the setwise domination of the selected-row law to the two weighted
occupancies of one column. No assumption on the absence of atoms is needed.
-/

open MeasureTheory
open scoped ENNReal

namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y]

private lemma probability_le_one (ν : Measure Y) [IsProbabilityMeasure ν] (S : Set Y) :
    ν.real S ≤ 1 := by
  simp

private lemma combined_mass (n : ℕ) {ν α β : Measure Y}
    [IsFiniteMeasure ν] [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hdom : α + (n : ℝ≥0∞) • β ≤ (n : ℝ≥0∞) • ν) (S : Set Y) :
    α.real S + n*β.real S ≤ n*ν.real S := by
  have hs (μ : Measure Y) [IsFiniteMeasure μ] : ((n : ℝ≥0∞) • μ) S ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
  have h : (α + (n : ℝ≥0∞) • β).real S ≤ ((n : ℝ≥0∞) • ν).real S :=
    ENNReal.toReal_mono (hs ν) (hdom S)
  rw [measureReal_add_apply (measure_ne_top _ _) (hs β)] at h
  simpa using h

/-- The positive part in S and the negative part outside S are controlled
by the same concave kernel on nested sets bracketing S. -/
private lemma mass_min (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {ν ξ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] {D : Set Y}
    (hξ : ∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^(n+1))
    (hD : MeasurableSet D) (heq : α.real Set.univ = β.real Set.univ)
    (haD : ∀ S : Set Y, MeasurableSet S → α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D))
    (hbD : ∀ S : Set Y, MeasurableSet S → β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ))
    (S : Set Y) (hS : MeasurableSet S) :
    min (c*α.real S) (c*α.real Set.univ - c*β.real S) ≤
      c*(1-ν.real S)*(1-(1-ν.real S)^n) := by
  have hk (T : Set Y) (hT : MeasurableSet T) :
      c*(ξ.real T - ν.real T) ≤ c*(1-ν.real T)*(1-(1-ν.real T)^n) := by
    calc
      _ ≤ c * (1 - (1 - ν.real T)^(n+1) - ν.real T) :=
        mul_le_mul_of_nonneg_left (sub_le_sub (hξ T hT) le_rfl) hc
      _ = _ := by rw [pow_succ]; ring
  have hsub : S ⊆ (Sᶜ ∩ Dᶜ)ᶜ := fun _ hx h ↦ h.1 hx
  refine le_trans (min_le_min ?_ ?_) (kernel_nat_min n hc measureReal_nonneg
    (measureReal_mono (μ := ν) (show S ∩ D ⊆ S from Set.inter_subset_left))
    (measureReal_mono hsub) (probability_le_one ν _))
  · rw [haD S hS]
    exact hk _ (hS.inter hD)
  · have hcomp := hS.compl.inter hD.compl
    have h : c*α.real Set.univ - c*β.real S =
        c*(ξ.real (Sᶜ ∩ Dᶜ)ᶜ - ν.real (Sᶜ ∩ Dᶜ)ᶜ) := by
      rw [heq, ← mul_sub, ← measureReal_compl hS, hbD Sᶜ hS.compl,
        probReal_compl_eq_one_sub hcomp, probReal_compl_eq_one_sub hcomp]
      ring
    rw [h]
    exact hk _ hcomp.compl

/-- All geometric side conditions of the scalar cost estimate, uniformly in
the exponent. The common multiplier c keeps the two masses on the same scale. -/
private lemma column_bounds (n : ℕ) (c k : ℝ) (hc : 0 ≤ c) (hk : c*n = k)
    {ν ξ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] {D : Set Y}
    (hξ : ∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^(n+1))
    (hD : MeasurableSet D) (heq : α.real Set.univ = β.real Set.univ)
    (hdom : α + (n : ℝ≥0∞) • β ≤ (n : ℝ≥0∞) • ν) (hb : β ≤ ν)
    (haD : ∀ S : Set Y, MeasurableSet S → α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D))
    (hbD : ∀ S : Set Y, MeasurableSet S → β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ))
    (S : Set Y) (hS : MeasurableSet S) :
    let A := c*α.real S
    let B := c*β.real S
    let M := c*α.real Set.univ
    let q := ν.real S
    q ∈ Set.Icc (0:ℝ) 1 ∧ M ≤ c ∧
    A ∈ Set.Icc (0:ℝ) M ∧ B ∈ Set.Icc (0:ℝ) M ∧
    A + n*B ≤ k*q ∧ (M-A) + n*(M-B) ≤ k*(1-q) ∧
    min A (M-B) ≤ c*(1-q)*(1-(1-q)^n) := by
  intro A B M q
  refine ⟨⟨measureReal_nonneg, probability_le_one ν S⟩, ?_, ?_, ?_, ?_, ?_,
    mass_min n hc hξ hD heq haD hbD S hS⟩
  · have hb1 : β.real Set.univ ≤ ν.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) (hb Set.univ)
    unfold M
    rw [heq]
    exact mul_le_of_le_one_right hc (hb1.trans (probability_le_one ν Set.univ))
  · exact ⟨mul_nonneg hc measureReal_nonneg,
      mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ S)) hc⟩
  · unfold M
    rw [heq]
    exact ⟨mul_nonneg hc measureReal_nonneg,
      mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ S)) hc⟩
  · unfold A B q
    rw [← hk]
    linarith only [mul_le_mul_of_nonneg_left (combined_mass n hdom S) hc]
  · have hs := combined_mass n hdom Sᶜ
    rw [measureReal_compl hS, measureReal_compl hS, probReal_compl_eq_one_sub hS,
      ← heq] at hs
    unfold M A B q
    rw [← hk]
    linarith only [mul_le_mul_of_nonneg_left hs hc]

private lemma cost_zero {A B M q C ρ : ℝ}
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C) (hM : M ≤ 0)
    (ha : A ∈ Set.Icc (0:ℝ) M) (hb : B ∈ Set.Icc (0:ℝ) M) :
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ C*Real.negMulLog q := by
  rw [le_antisymm (ha.2.trans hM) ha.1, le_antisymm (hb.2.trans hM) hb.1]
  simpa using mul_nonneg hC (Real.negMulLog_nonneg hq.1 hq.2)

/-- Cost of a measurable column for exponent 6, including equal laws. -/
theorem set_cost_tight {ν ξ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] {D : Set Y} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hξ : ∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^7)
    (hD : MeasurableSet D) (heq : α.real Set.univ = β.real Set.univ)
    (hdom : α + (6 : ℝ≥0∞) • β ≤ (6 : ℝ≥0∞) • ν) (hb : β ≤ ν)
    (haD : ∀ S : Set Y, MeasurableSet S → α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D))
    (hbD : ∀ S : Set Y, MeasurableSet S → β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ))
    (S : Set Y) (hS : MeasurableSet S) :
    let A := 5/6*α.real S
    let B := 5/6*β.real S
    let M := 5/6*α.real Set.univ
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ 0.777*Real.negMulLog (ν.real S) := by
  intro A B M
  obtain ⟨hq, hM', ha, hb', hs, hl, hmin⟩ :=
    column_bounds 6 (5/6) 5 (by norm_num) (by norm_num) hξ hD heq hdom hb haD hbD S hS
  rcases lt_or_ge 0 M with hM | hM
  · exact cost_bound_six (by norm_num) hq hM hM' hρ ha hb' hs hl hmin (m6_tight hq)
  · exact cost_zero hq (by norm_num) hM ha hb'

/-- Cost of a measurable column for exponent 6, including equal laws. -/
theorem set_cost {ν ξ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] {D : Set Y} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hξ : ∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^7)
    (hD : MeasurableSet D) (heq : α.real Set.univ = β.real Set.univ)
    (hdom : α + (6 : ℝ≥0∞) • β ≤ (6 : ℝ≥0∞) • ν) (hb : β ≤ ν)
    (haD : ∀ S : Set Y, MeasurableSet S → α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D))
    (hbD : ∀ S : Set Y, MeasurableSet S → β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ))
    (S : Set Y) (hS : MeasurableSet S) :
    let A := 5/6*α.real S
    let B := 5/6*β.real S
    let M := 5/6*α.real Set.univ
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ 0.78*Real.negMulLog (ν.real S) :=
  (set_cost_tight hρ hξ hD heq hdom hb haD hbD S hS).trans
    (mul_le_mul_of_nonneg_right (by norm_num)
      (Real.negMulLog_nonneg measureReal_nonneg (probability_le_one ν S)))

/-- Cost of a measurable column for exponent 7, including equal laws. -/
theorem set_cost_seven {ν ξ : Measure Y} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {α β : Measure Y} [IsFiniteMeasure α] [IsFiniteMeasure β] {D : Set Y} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hξ : ∀ S : Set Y, MeasurableSet S → ξ.real S ≤ 1 - (1 - ν.real S)^8)
    (hD : MeasurableSet D) (heq : α.real Set.univ = β.real Set.univ)
    (hdom : α + (7 : ℝ≥0∞) • β ≤ (7 : ℝ≥0∞) • ν) (hb : β ≤ ν)
    (haD : ∀ S : Set Y, MeasurableSet S → α.real S = ξ.real (S ∩ D) - ν.real (S ∩ D))
    (hbD : ∀ S : Set Y, MeasurableSet S → β.real S = ν.real (S ∩ Dᶜ) - ξ.real (S ∩ Dᶜ))
    (S : Set Y) (hS : MeasurableSet S) :
    let A := 6/7*α.real S
    let B := 6/7*β.real S
    let M := 6/7*α.real Set.univ
    (1/2:ℝ)*A*(1-B/M)+ρ*B*(1-A/M) ≤ 0.879*Real.negMulLog (ν.real S) := by
  intro A B M
  obtain ⟨hq, hM', ha, hb', hs, hl, hmin⟩ :=
    column_bounds 7 (6/7) 6 (by norm_num) (by norm_num) hξ hD heq hdom hb haD hbD S hS
  rcases lt_or_ge 0 M with hM | hM
  · exact cost_bound_seven hq hM hM' hρ ha hb' hs hl hmin (m7_bound hq)
  · exact cost_zero hq (by norm_num) hM ha hb'

end JointEntropy
