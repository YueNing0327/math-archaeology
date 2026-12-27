import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
The height-only kernel in paths.md (8). Here ν is already the conditional
probability on the bad rows. No length or height on the column axis is rescaled.
-/
noncomputable section
open MeasureTheory
namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {ν ξ : Measure Y} {v : Y → ℝ}
  {b p q : ℝ}

def kernel (p q : ℝ) : ℝ :=
  (1 - 1/p) * (1-q) * (1-(1-q)^p)

def level (ν : Measure Y) (v : Y → ℝ) (t : ℝ) : ℝ :=
  ν.real {y | t < v y}

def T2 (b p : ℝ) (ν : Measure Y) (v : Y → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), b * kernel p (level ν v t)

/-- The quotient form in paths.md. Only the product with the level length
is used; its value is zero at the empty level. -/
def heightFactor (p q : ℝ) : ℝ :=
  (1 - 1/p) * (1-q) / q * (1-(1-q)^p)

theorem T2_paths (hb : 0 < b) (ℓ : ℝ → ℝ) (hℓ : ∀ t, ℓ t = b * level ν v t) :
    T2 b p ν v = ∫ t in Set.Ioi (0 : ℝ), ℓ t * heightFactor p (ℓ t / b) := by
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [hℓ t, mul_div_cancel_left₀ _ hb.ne']
  by_cases h : level ν v t = 0
  · simp [h, kernel]
  · unfold kernel heightFactor
    field_simp

theorem T2_div (hb : 0 < b) :
    T2 b p ν v / b = ∫ t in Set.Ioi (0 : ℝ), kernel p (level ν v t) := by
  rw [T2, integral_const_mul, mul_div_cancel_left₀ _ hb.ne']

theorem kernel_nonneg (hp : 1 < p) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ kernel p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn := sub_nonneg.mpr hq.2
  exact mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp0).mpr (by simpa using hp.le))) hn)
    (sub_nonneg.mpr (Real.rpow_le_one hn (sub_le_self _ hq.1) hp0.le))

theorem kernel_mono {r : ℝ} (hp : 1 < p) (hr : p ≤ r)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : kernel p q ≤ kernel r q := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hr0 := hp0.trans_le hr
  have hn := sub_nonneg.mpr hq.2
  have hq' := sub_le_self (1 : ℝ) hq.1
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le hp0 hr) 1) hn)
    (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge' hn hq' hp0.le hr) 1)
    (sub_nonneg.mpr (Real.rpow_le_one hn hq' hp0.le))
    (mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hr0).mpr (by simpa using hp.le.trans hr))) hn)

theorem kernel_nat (n : ℕ) (q : ℝ) :
    kernel n q = (1 - 1/(n:ℝ)) * ((1-(1-q)^(n+1))-q) := by
  unfold kernel
  rw [Real.rpow_natCast, pow_succ]
  ring

theorem kernel_six (q : ℝ) :
    kernel 6 q = 5/6 * ((1-(1-q)^7)-q) := by
  convert kernel_nat 6 q using 1
  norm_num

theorem kernel_seven (q : ℝ) :
    kernel 7 q = 6/7 * ((1-(1-q)^8)-q) := by
  convert kernel_nat 7 q using 1
  norm_num

theorem level_mem [IsProbabilityMeasure ν] (v : Y → ℝ) (t : ℝ) :
    level ν v t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem T2_nonneg [IsProbabilityMeasure ν] (hb : 0 ≤ b) (hp : 1 < p) :
    0 ≤ T2 b p ν v :=
  integral_nonneg fun t => mul_nonneg hb (kernel_nonneg hp (level_mem v t))

theorem level_integrable (hm : Measurable v) (hv : Integrable v ν)
    (hv0 : ∀ y, 0 ≤ v y) :
    Integrable (level ν v) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hm' : Antitone fun t : ℝ => ν {y | t < v y} :=
    fun _ _ hst => measure_mono fun _ h => lt_of_le_of_lt hst h
  refine integrable_toReal_of_lintegral_ne_top hm'.measurable.aemeasurable ?_
  rw [← lintegral_eq_lintegral_meas_lt ν (Filter.Eventually.of_forall hv0) hm.aemeasurable]
  exact hv.lintegral_lt_top.ne

/-- The law of the tallest of n+1 independent rows gives an exact
layer envelope at exponent n, and hence an upper bound for 1 < p ≤ n. -/
theorem layer_bound_nat [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ] (n : ℕ)
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1 : ℝ) (n:ℝ)) (hm : Measurable v)
    (hv : Integrable v ν) (hw : Integrable v ξ) (hv0 : ∀ y, 0 ≤ v y)
    (hξ : ∀ t : ℝ, ξ.real {y | t < v y} = 1 - (1 - ν.real {y | t < v y})^(n+1)) :
    T2 b p ν v / b ≤ (1 - 1/(n:ℝ)) * ((∫ y, v y ∂ξ) - ∫ y, v y ∂ν) := by
  have hv₁ := level_integrable hm hv hv0
  have hw₁ := level_integrable hm hw hv0
  have hdom : ∀ t, kernel p (level ν v t) ≤ (1 - 1/(n:ℝ)) * (level ξ v t - level ν v t) := by
    intro t
    refine (kernel_mono hp.1 hp.2 (level_mem v t)).trans_eq ?_
    rw [kernel_nat]
    unfold level
    rw [hξ]
  have hint := (hw₁.sub hv₁).const_mul ((1 - 1/(n:ℝ)) : ℝ)
  have hl : Measurable (level ν v) :=
    Measurable.ennreal_toReal (Antitone.measurable
      (fun _ _ hst => measure_mono (fun _ h => lt_of_le_of_lt hst h)))
  have hc : Continuous (kernel p) := by
    have hp0 : 0 ≤ p := zero_le_one.trans hp.1.le
    unfold kernel
    exact (continuous_const.mul (continuous_const.sub continuous_id')).mul
      (continuous_const.sub ((continuous_const.sub continuous_id').rpow_const (fun _ => .inr hp0)))
  have hki : Integrable (fun t => kernel p (level ν v t)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hint.mono_nonneg (hc.measurable.comp hl).aestronglyMeasurable
      (.of_forall fun t => kernel_nonneg hp.1 (level_mem v t)) (.of_forall hdom)
  rw [T2_div hb, hw.integral_eq_integral_meas_lt (.of_forall hv0),
    hv.integral_eq_integral_meas_lt (.of_forall hv0)]
  change _ ≤ (1 - 1/(n:ℝ)) * ((∫ t in Set.Ioi (0 : ℝ), level ξ v t) -
    ∫ t in Set.Ioi (0 : ℝ), level ν v t)
  rw [← integral_sub hw₁ hv₁, ← integral_const_mul]
  exact integral_mono hki hint hdom

/-- Uniform envelope for real exponents. At p=6 the envelope is exact:
ξ is the law of the tallest of seven independent rows. -/
theorem layer_bound [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1 : ℝ) 6) (hm : Measurable v)
    (hv : Integrable v ν) (hw : Integrable v ξ) (hv0 : ∀ y, 0 ≤ v y)
    (hξ : ∀ t : ℝ, ξ.real {y | t < v y} = 1 - (1 - ν.real {y | t < v y})^7) :
    T2 b p ν v / b ≤ 5/6 * ((∫ y, v y ∂ξ) - ∫ y, v y ∂ν) := by
  convert layer_bound_nat 6 hb (by simpa using hp) hm hv hw hv0 hξ using 1
  norm_num

/-- Uniform envelope for real exponents. At p=7 the envelope is exact:
ξ is the law of the tallest of eight independent rows. -/
theorem layer_bound_seven [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (hb : 0 < b) (hp : p ∈ Set.Ioc (1 : ℝ) 7) (hm : Measurable v)
    (hv : Integrable v ν) (hw : Integrable v ξ) (hv0 : ∀ y, 0 ≤ v y)
    (hξ : ∀ t : ℝ, ξ.real {y | t < v y} = 1 - (1 - ν.real {y | t < v y})^8) :
    T2 b p ν v / b ≤ 6/7 * ((∫ y, v y ∂ξ) - ∫ y, v y ∂ν) := by
  convert layer_bound_nat 7 hb (by simpa using hp) hm hv hw hv0 hξ using 1
  norm_num

/-- Start with the unnormalized bad-row measure μ, of total length b.
Dividing the row measure by b leaves v and the variable t unchanged. -/
theorem T2_normalize {μ : Measure Y} [IsFiniteMeasure μ] (p : ℝ) (v : Y → ℝ)
    (hb : 0 < b) (hμ : μ.real Set.univ = b) :
    let ν := (ENNReal.ofReal b)⁻¹ • μ
    IsProbabilityMeasure ν ∧
    (∀ t, level μ v t = b * level ν v t) ∧
    (∫ y, v y ∂μ) = b * (∫ y, v y ∂ν) ∧
    T2 b p ν v = ∫ t in Set.Ioi (0 : ℝ), level μ v t * heightFactor p (level μ v t / b) := by
  have hlevel : ∀ t, level μ v t = b * level ((ENNReal.ofReal b)⁻¹ • μ) v t := by
    intro t
    rw [level, level, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hb.le, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  refine ⟨⟨?_⟩, hlevel, ?_, T2_paths hb _ hlevel⟩
  · have he : μ Set.univ = ENNReal.ofReal b := by rw [← hμ, ofReal_measureReal]
    rw [smul_apply, smul_eq_mul, he]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hb).ne' ENNReal.ofReal_ne_top
  · rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hb.le, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]

end JointEntropy
