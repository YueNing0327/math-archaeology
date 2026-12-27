import JointEntropy.Allocation
import JointEntropy.Price
import JointEntropy.Second
import JointEntropy.Condition
import JointEntropy.Measurable

/-!
Joint entropy for the original (unconditioned) row law δ.
The conclusion uses the original column occupancy, height integral, and
the height-only kernel of paths (8). The only restriction on the row law
is that it be a probability. It may have atoms.
-/
noncomputable section
open MeasureTheory Function Set
namespace JointEntropy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {δ : Measure Y} [IsProbabilityMeasure δ]
    {v : Y → ℝ} {f : Y → X → ℝ} {b ρ p t C d : ℝ}

/-- eight §1 (1) at an arbitrary admissible price. This *reduction* takes
the separate normalized height estimate as input, not the joint inequality. -/
theorem joint_of_second
    (hb : b ∈ Ioc (0:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hρ : 0 < ρ) (ht : t ∈ Icc 0 (cap ρ b)) (hC : 0 < C)
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ)
    (hT : T2 b p (badLaw δ v) v / b ≤ C * entropy μ (occ (badLaw δ v) f)) :
    t*(∫ y, v y ∂δ) + (1-ρ*t)/C * rawT2 b p δ v ≤ entropy μ (occ δ f) := by
  obtain ⟨htρ, htb⟩ := (le_cap_iff hρ).mp ht.2
  obtain ⟨hbad, hi, hV, _⟩ := bad_data hm hv hv0 hb.1 he
  have hcol (x : X) : Integrable (fun y => f y x) δ :=
    binary_integrable (hf.comp measurable_prodMk_right) (fun y => hf01 y x)
  rw [rawT2_eq p hm hv hv0 hb.1 he, hV, funext (mixture hm hcol he)]
  rcases hb.2.eq_or_lt with h | h
  · -- All rows bad. In particular t = 0; no good-row probability is introduced.
    subst h
    have ht0 : t = 0 := le_antisymm (by simpa [price] using htb) ht.1
    rw [ht0]
    simp only [zero_mul, mul_zero, sub_zero, one_mul, sub_self, zero_add]
    rw [one_div, inv_mul_le_iff₀ hC]
    simpa using hT
  obtain ⟨hgood, hz⟩ := good_data hm hv0 h he
  have hmem := fun y x => binary_mem (hf01 y x)
  have hi' (ν : Measure Y) [IsProbabilityMeasure ν] : Integrable (uncurry f) (ν.prod μ) :=
    binary_integrable hf (fun q => hf01 q.1 q.2)
  refine allocation hb hρ.le ht.1 htb htρ hC (hi' (badLaw δ v)) (hi' (goodLaw δ v))
    hmem hmem hi ?_ hT
  filter_upwards with y
  filter_upwards [hz] with z hzero
  simpa only [hzero, sub_zero] using hgeo y z

/-- The all-proportions inequality with the actual p ≤ 6 kernel.
No entropy inequality is assumed. -/
theorem full_allocation
    (hb : b ∈ Ioc (0:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hp : p ∈ Ioc (1:ℝ) 6) (hρ : ρ ∈ Ioc (0:ℝ) (1/8)) (ht : t ∈ Icc 0 (cap ρ b))
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    t*(∫ y, v y ∂δ) + (1-ρ*t)/0.78 * rawT2 b p δ v ≤ entropy μ (occ δ f) := by
  obtain ⟨hpbad, hi, _, _⟩ := bad_data hm hv hv0 hb.1 he
  exact joint_of_second hb he hρ.1 ht (by norm_num) hf hf01 hm hv hv0 hgeo
    (second_bound hb.1 hp (Ioc_subset_Icc_self hρ) hf hf01 hm hi hv0 hgeo)

/-- joint.md (1), both comparisons, from a directed row inequality. -/
theorem joint_entropy
    (hb : b ∈ Icc (1/2:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hp : p ∈ Ioc (1:ℝ) 6) (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + rate d * f z x * (1-f y x)) ∂μ) :
    price b*(∫ y, v y ∂δ) + keep d b/0.78 * rawT2 b p δ v ≤ entropy μ (occ δ f) ∧
    price b*(∫ y, v y ∂δ) + (1-d)/0.78 * rawT2 b p δ v ≤
      price b*(∫ y, v y ∂δ) + keep d b/0.78 * rawT2 b p δ v := by
  have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hb.1], hb.2⟩
  have hr := rate_strict_bounds hd
  have hprice := price_bounds hb hd
  have ht : price b ∈ Icc 0 (cap (rate d) b) :=
    ⟨price_nonneg (Ioc_subset_Icc_self hb'), (le_cap_iff hr.1).mpr ⟨hprice.1, le_rfl⟩⟩
  refine ⟨full_allocation hb' he hp ⟨hr.1, hr.2.le⟩ ht hf hf01 hm hv hv0 hgeo, ?_⟩
  have hbad := (bad_data hm hv hv0 hb'.1 he).1
  rw [rawT2_eq p hm hv hv0 hb'.1 he]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hprice.2 (by norm_num)) (T2_nonneg hb'.1.le hp.1)) _

/-- Finite real column measure, initial open intervals as comparison rows.
Both the geometric hypothesis and the regularity of the height are proved. -/
theorem initial_data {ξ : Measure ℝ} [IsFiniteMeasure ξ] {a : Y → ℝ → ℝ}
    (hρ : 0 ≤ ρ) (ha : Measurable (uncurry a)) (ha01 : ∀ y x, a y x = 0 ∨ a y x = 1)
    (hdef : ∀ y, v y = prefixHeight ξ ρ initialRow (a y)) :
    Measurable v ∧ Integrable v δ ∧ (∀ y, 0 ≤ v y) ∧
    ∀ y z, v y - v z ≤
      ∫ x, (a y x * (1-a z x)/2 + ρ * a z x * (1-a y x)) ∂ξ := by
  have hmem := fun y x => binary_mem (ha01 y x)
  rw [funext hdef]
  refine ⟨initialHeight_measurable hρ ha hmem, initialHeight_integrable hρ ha hmem,
    fun y => prefixHeight_nonneg hρ initialRow_mem (hmem y), ?_⟩
  intro y z
  have hik (s : Ici (0:ℝ)) : Integrable (initialRow s) ξ :=
    rowIndicator_integrable measurableSet_Ioo (measure_ne_top _ _)
  have hia (w : Y) : Integrable (a w) ξ :=
    binary_integrable (ha.comp measurable_prodMk_left) (ha01 w)
  exact prefixHeight_sub_le' hρ hik initialRow_mem (hia y) (hia z) (hmem y) (hmem z)

theorem joint_initial {ξ : Measure ℝ} [IsFiniteMeasure ξ] {a : Y → ℝ → ℝ}
    (hb : b ∈ Icc (1/2:ℝ) 1) (hp : p ∈ Ioc (1:ℝ) 6) (hd : d ∈ Icc (1/6:ℝ) 0.173)
    (ha : Measurable (uncurry a)) (ha01 : ∀ y x, a y x = 0 ∨ a y x = 1)
    (hdef : ∀ y, v y = prefixHeight ξ (rate d) initialRow (a y))
    (he : δ.real {y | 0 < v y} = b) :
    price b*(∫ y, v y ∂δ) + keep d b/0.78 * rawT2 b p δ v ≤ entropy ξ (occ δ a) ∧
    price b*(∫ y, v y ∂δ) + (1-d)/0.78 * rawT2 b p δ v ≤
      price b*(∫ y, v y ∂δ) + keep d b/0.78 * rawT2 b p δ v := by
  obtain ⟨hm, hi, hv0, hg⟩ := initial_data (δ := δ) (rate_bounds hd).1 ha ha01 hdef
  exact joint_entropy hb he hp hd ha ha01 hm hi hv0 hg

end JointEntropy
