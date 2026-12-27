import JointEntropy.CompLimitRefund
import JointEntropy.CompDelta
import JointEntropy.CompProfile
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Continuity of the compensation bill as the sections converge almost
everywhere in a finite common envelope. Although an individual tag may
diverge at zero length, the *mass times the tag* is continuous there. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Comp

variable {U : Set ℝ} {r : ℝ} {w : ℝ → ℝ} {A : ℕ → Set ℝ} {B : Set ℝ}

/-- For a fixed integrand, only integrability on the envelope is needed. -/
theorem section_integral_limit (hU : MeasurableSet U) (hw : IntegrableOn w U)
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U) (hb : MeasurableSet B)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => ∫ y in A n, w y) atTop (𝓝 (∫ y in B, w y)) := by
  simp_rw [← integral_indicator (hm _), ← integral_indicator hb]
  refine tendsto_integral_of_dominated_convergence (fun y => ‖U.indicator w y‖)
    (fun n => ((integrable_indicator_iff (hm n)).mpr (hw.mono_set (hs n))).aestronglyMeasurable)
    ((integrable_indicator_iff hU).mpr hw).norm ?_ ?_
  · intro n
    filter_upwards with y
    by_cases hy : y ∈ A n
    · rw [indicator_of_mem hy, indicator_of_mem (hs n hy)]
    · rw [indicator_of_notMem hy, norm_zero]
      exact norm_nonneg _
  · filter_upwards [hc] with y hy
    apply tendsto_const_nhds.congr'
    filter_upwards [hy] with n hn
    by_cases hy' : y ∈ B
    · rw [indicator_of_mem hy', indicator_of_mem (hn.mpr hy')]
    · rw [indicator_of_notMem hy', indicator_of_notMem (mt hn.mp hy')]

theorem section_length_limit (hU : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U)
    (hb : MeasurableSet B) (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => volume.real (A n)) atTop (𝓝 (volume.real B)) := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    section_integral_limit hU (integrableOn_const (C := (1:ℝ)) hf) hm hs hb hc

/-- The two one-sided discrepancies tend to zero separately. -/
theorem delta_limit (hU : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U)
    (hb : MeasurableSet B) (hbs : B ⊆ U)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => delta (A n)) atTop (𝓝 (delta B)) := by
  have h₁ : Tendsto (fun n => volume.real (A n \ B)) atTop (𝓝 0) := by
    rw [← measureReal_empty (μ := (volume : Measure ℝ))]
    refine section_length_limit hU hf (fun n => (hm n).diff hb)
      (fun n => sdiff_subset.trans (hs n)) MeasurableSet.empty ?_
    filter_upwards [hc] with y hy
    filter_upwards [hy] with n hn
    simp [hn]
  have h₂ : Tendsto (fun n => volume.real (B \ A n)) atTop (𝓝 0) := by
    rw [← measureReal_empty (μ := (volume : Measure ℝ))]
    refine section_length_limit hU hf (fun n => hb.diff (hm n))
      (fun _ => sdiff_subset.trans hbs) MeasurableSet.empty ?_
    filter_upwards [hc] with y hy
    filter_upwards [hy] with n hn
    simp [hn]
  have hfa (n : ℕ) := measure_ne_top_of_subset (hs n) hf
  have hfb := measure_ne_top_of_subset hbs hf
  have hlo := (tendsto_const_nhds (x := delta B)).sub
    ((h₂.const_mul (Real.log 2)).add (h₁.const_mul 0.173))
  have hhi := (tendsto_const_nhds (x := delta B)).add
    ((h₁.const_mul (Real.log 2)).add (h₂.const_mul 0.173))
  simp only [mul_zero, add_zero, sub_zero] at hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => by linarith only [delta_diff hb (hm n) hfb (hfa n)])
    (fun n => by linarith only [delta_diff (hm n) hb (hfa n) hfb])

/-- No claim of continuity is made for the unweighted tag at zero. -/
private theorem mass_tag {l d : ℝ} (hv : Valid l d) :
    l * tag l d = l * Real.log l - d := by
  rw [tag, mul_sub]
  by_cases h : l = 0
  · have hd : d = 0 := le_antisymm (by simpa [h] using hv.2) hv.1
    simp [h, hd]
  rw [mul_div_cancel₀ _ h]

private theorem bill_shift {l d x : ℝ} {f : ℝ → ℝ} (hp : Profile l f) (hv : Valid l d) :
    |f (tag l d) - f x| ≤ 1.377*|l*Real.log l - d - l*x| := by
  rw [← mass_tag hv, ← mul_sub, abs_mul, abs_of_nonneg hp.nonneg]
  rcases le_total x (tag l d) with h|h
  · have h₀ := (mul_nonneg hp.nonneg (sub_nonneg.mpr h)).trans (hp.lower h)
    rw [abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr h), ← mul_assoc]
    exact hp.upper h
  rw [abs_sub_comm, abs_sub_comm (tag l d) x]
  have h₀ := (mul_nonneg hp.nonneg (sub_nonneg.mpr h)).trans (hp.lower h)
  rw [abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr h), ← mul_assoc]
  exact hp.upper h

/-- Fixed-tag DCT plus a price shift controlled by the weighted tag. -/
theorem curve_tag_limit (hr : 9 ≤ r) (hU : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hw : IntegrableOn w U) (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U)
    (hb : MeasurableSet B) (hbs : B ⊆ U)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => curve r w (A n) (tag (volume.real (A n)) (delta (A n)))) atTop
      (𝓝 (curve r w B (tag (volume.real B) (delta B)))) := by
  let x := tag (volume.real B) (delta B)
  have hbase : Tendsto (fun n => curve r w (A n) x) atTop (𝓝 (curve r w B x)) :=
    section_integral_limit hU (curve_integrable hr hU hf hw x) hm hs hb hc
  have ht := section_length_limit hU hf hm hs hb hc
  have hd := delta_limit hU hf hm hs hb hbs hc
  have hl := Real.continuous_mul_log.continuousAt.tendsto.comp ht
  have herror := (((hl.sub hd).sub (ht.mul_const x)).abs).const_mul (1.377 : ℝ)
  have he : volume.real B * Real.log (volume.real B) - delta B - volume.real B*x = 0 :=
    sub_eq_zero.mpr (mass_tag (delta_valid hb (measure_ne_top_of_subset hbs hf))).symm
  simp only [Function.comp_apply, he, abs_zero, mul_zero] at herror
  have hshift (n : ℕ) := bill_shift (x := x)
    (curve_profile hr (hm n) (measure_ne_top_of_subset (hs n) hf) (hw.mono_set (hs n)))
    (delta_valid (hm n) (measure_ne_top_of_subset (hs n) hf))
  have hlo := hbase.sub herror
  have hhi := hbase.add herror
  simp only [sub_zero, add_zero] at hlo hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun n => by linarith only [(abs_le.mp (hshift n)).1])
    (fun n => by linarith only [(abs_le.mp (hshift n)).2])

/-- Continuity of the complete compensated row charge. This includes
vanishing limiting sections and does not require convergence of their tags. -/
theorem total_limit (hr : 9 ≤ r) (hU : MeasurableSet U) (hf : volume U ≠ ⊤)
    (hw : IntegrableOn w U) (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ U)
    (hb : MeasurableSet B) (hbs : B ⊆ U)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => total r w (A n)) atTop (𝓝 (total r w B)) :=
  (curve_tag_limit hr hU hf hw hm hs hb hbs hc).add
    (refund_limit (section_length_limit hU hf hm hs hb hc) (delta_limit hU hf hm hs hb hbs hc)
      (fun _ => measureReal_nonneg) (fun n => delta_valid (hm n) (measure_ne_top_of_subset (hs n) hf)))

end JointEntropy.Comp
end
