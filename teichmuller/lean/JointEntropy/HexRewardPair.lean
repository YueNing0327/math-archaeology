import JointEntropy.HexRewardPairLayer
import JointEntropy.HexSetCost
import JointEntropy.HexLaw

/-! The six-dimensional second-layer reward, for arbitrary probability
row spaces with finitely many height values and finite column measures. -/
open MeasureTheory Set
namespace JointEntropy.Hex

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {v : Y → ℝ} {f : Y → X → ℝ} {ρ a m : ℝ} {K : ℝ → ℝ}

/-- No continuity premise on K is needed for finite-range heights:
its layer integral is the difference of two ordinary expected heights. -/
theorem reward_bound (hK : Domination K a m) (hρ : ρ ∈ Icc (0:ℝ) 0.116)
    (hf : Measurable (Function.uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hfin : (range v).Finite) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤ ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    (∫ t in Ioi (0:ℝ), K (level ν v t)) ≤ ∫ x, reward a m (occ ν f x) ∂μ := by
  obtain ⟨ξ, hprob, hset, hlevel⟩ := exists_law ν hm hfin hK.conc hK.zero hK.one hK.right
  have hle := reward_law_dominated hK hset
  have hv : Integrable v ν := reward_integrable_height hm hfin
  have hvξ : Integrable v ξ := reward_integrable_height hm hfin
  rw [reward_layers hm hv hvξ hv0 hlevel]
  obtain ⟨α, β, D, hD, hα, hβ, hsplit, _, hβν, haD, hbD⟩ := exists_split_seven hle
  exact reward_difference hf hf01 hv hvξ hgeo hsplit hβν
    (fun heq => set_cost hK hρ hset hD heq haD hbD)

end JointEntropy.Hex
