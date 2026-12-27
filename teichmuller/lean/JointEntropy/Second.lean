import JointEntropy.Layer
import JointEntropy.MaxLaw
import JointEntropy.Split
import JointEntropy.SetCost
import JointEntropy.Pair

/-!
For P = 6 or 7 compare the maximum law ξ of P+1 independent rows
with the conditional bad-row law ν. Their difference has total mass zero;
split it into α and β before averaging any directed row costs.
-/
open MeasureTheory Set
open scoped ENNReal

namespace JointEntropy

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ b p : ℝ}

/-- The law-difference argument is independent of the exponent. -/
private theorem max_difference_bound {ξ α β : Measure Y}
    [IsProbabilityMeasure ξ] [IsFiniteMeasure α] [IsFiniteMeasure β]
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hv : Integrable v ν) (hvξ : Integrable v ξ)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ)
    (hsplit : α + ν = β + ξ) (hβν : β ≤ ν)
    (hc : α.real univ = β.real univ → ∀ S : Set Y, MeasurableSet S →
      let A := γ * α.real S
      let B := γ * β.real S
      let M := γ * α.real univ
      (1/2 : ℝ)*A*(1-B/M) + ρ*B*(1-A/M) ≤ C*Real.negMulLog (ν.real S)) :
    γ * ((∫ y, v y ∂ξ) - ∫ y, v y ∂ν) ≤ C * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  have heq : α.real univ = β.real univ := by
    have h := congrArg (fun δ : Measure Y => δ.real univ) hsplit
    simpa only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      probReal_univ, add_left_inj] using h
  have hvβ := hv.mono_measure hβν
  have hvα : Integrable v α := by
    have hs := hvβ.add_measure hvξ
    rw [← hsplit] at hs
    exact hs.mono_measure (fun S => self_le_add_right (α S) (ν S))
  have hd : (∫ y, v y ∂ξ) - (∫ y, v y ∂ν) = (∫ y, v y ∂α) - ∫ y, v y ∂β := by
    have h := congrArg (fun δ : Measure Y => ∫ y, v y ∂δ) hsplit
    rw [integral_add_measure hvα hv, integral_add_measure hvβ hvξ] at h
    linarith only [h]
  rw [hd]
  exact pair_bound_weighted hγ hC hf hf01 hvα hvβ hgeo heq (hc heq)

/-- The normalized bad-row estimate with the tighter exponent-six constant. The hypotheses are
on individual rows, not a pre-existing entropy or integral bound. -/
theorem second_bound_tight
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1:ℝ) 6) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    T2 b p ν v / b ≤ 0.777 * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  obtain ⟨ξ, hprob, hle, hset, hlevel⟩ := exists_maxLaw ν hm
  have hvξ : Integrable v ξ :=
    (hv.smul_measure (c := (7 : ℝ≥0∞)) (by norm_num)).mono_measure hle
  refine (layer_bound hb hp hm hv hvξ hv0 hlevel).trans ?_
  obtain ⟨α, β, D, hD, hα, hβ, hsplit, hdom, hβν, haD, hbD⟩ := exists_split hle
  exact max_difference_bound (γ := 5/6) (by norm_num) (by norm_num)
    hf hf01 hv hvξ hgeo hsplit hβν (fun heq => set_cost_tight hρ hset hD heq hdom hβν haD hbD)

/-- The normalized bad-row estimate of joint.md §2. The hypotheses are
on individual rows, not a pre-existing entropy or integral bound. -/
theorem second_bound
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1:ℝ) 6) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    T2 b p ν v / b ≤ 0.78 * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  have h := second_bound_tight hb hp hρ hf hf01 hm hv hv0 hgeo
  have h0 : 0 ≤ T2 b p ν v / b := div_nonneg (T2_nonneg hb.le hp.1) hb.le
  linarith only [h, h0]

/-- The exponent-seven anchor, before scaling to p slightly above seven. -/
theorem second_bound_seven_base
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1:ℝ) 7) (hρ : ρ ∈ Set.Icc (0:ℝ) (1/8))
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v ν) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    T2 b p ν v / b ≤ 0.879 * (∫ x, Real.negMulLog (occ ν f x) ∂μ) := by
  obtain ⟨ξ, hprob, hle, hset, hlevel⟩ := exists_maxLaw_eight ν hm
  have hvξ : Integrable v ξ :=
    (hv.smul_measure (c := (8 : ℝ≥0∞)) (by norm_num)).mono_measure hle
  refine (layer_bound_seven hb hp hm hv hvξ hv0 hlevel).trans ?_
  obtain ⟨α, β, D, hD, hα, hβ, hsplit, hdom, hβν, haD, hbD⟩ := exists_split_seven hle
  exact max_difference_bound (γ := 6/7) (by norm_num) (by norm_num)
    hf hf01 hv hvξ hgeo hsplit hβν (fun heq => set_cost_seven hρ hset hD heq hdom hβν haD hbD)

end JointEntropy
