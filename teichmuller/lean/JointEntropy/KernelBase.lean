import JointEntropy.KernelCosts
import JointEntropy.KernelTail

/-! Exact baseline integral in paths §4. We leave the physical height
coordinate unchanged and absorb the base length into Z on the tail.
This also handles empty lines without cancelling a power of their length. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {d : ℕ} {p b Z : ℝ} {c : Pt d}

/-- The constant portion below b plus the variable tail above b. -/
theorem shade_base (hp : 1 < p) (hZ : 0 ≤ Z) (hb : 0 ≤ b) :
    IntegrableOn (fun t => shade p Z (min 1 (b/t))) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), shade p Z (min 1 (b/t))) = b * (Z * disc p Z) := by
  let f := fun t => shade p Z (min 1 (b/t))
  have hlo : EqOn f (fun _ => shade p Z 1) (Ioc 0 b) := by
    intro t ht
    simp only [f, min_eq_left ((one_le_div ht.1).mpr ht.2)]
  have hhi : EqOn f (fun t => shade p (Z*b^p) (1/t)) (Ioi b) := by
    intro t ht
    have ht0 := hb.trans_lt (mem_Ioi.mp ht)
    change shade p Z (min 1 (b/t)) = shade p (Z*b^p) (1/t)
    rw [min_eq_right ((div_le_one ht0).mpr (mem_Ioi.mp ht).le), shade, shade,
      show b/t = b*(1/t) by ring, Real.mul_rpow hb (one_div_nonneg.mpr ht0.le), mul_assoc]
  obtain ⟨hti, hte⟩ := shade_tail hp (mul_nonneg hZ (Real.rpow_nonneg hb p)) hb
  have hil : IntegrableOn f (Ioc 0 b) :=
    (integrableOn_const measure_Ioc_lt_top.ne).congr_fun hlo.symm measurableSet_Ioc
  have hih : IntegrableOn f (Ioi b) := hti.congr_fun hhi.symm measurableSet_Ioi
  have hp0 := zero_lt_one.trans hp
  have hpow : (b^p + Z*b^p)^(1/p) = b * (1+Z)^(1/p) := by
    rw [show b^p + Z*b^p = b^p*(1+Z) by ring,
      Real.mul_rpow (Real.rpow_nonneg hb _) (by positivity),
      one_div, Real.rpow_rpow_inv hb hp0.ne']
  have he : (1+Z)^(1/p) = disc p Z * (1+Z) := by
    have hz : 0 < 1+Z := by positivity
    rw [disc, gamma, neg_sub, Real.rpow_sub_one hz.ne', div_mul_cancel₀ _ hz.ne']
  change IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), f t) = _
  rw [← Ioc_union_Ioi_eq_Ioi hb]
  refine ⟨hil.union hih, ?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hil hih,
    setIntegral_congr_fun measurableSet_Ioc hlo, setIntegral_congr_fun measurableSet_Ioi hhi,
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hb, smul_eq_mul,
    hte, hpow, he, shade, Real.one_rpow, mul_one]
  ring

private theorem coeff_power (p : ℝ) (hc : 0 ≤ c) (u : Pt d) (k : Fin d) :
    coeff p c u k * powerSum p c u = c k * |u k|^p := by
  have h (j : Fin d) (_ : j ∈ Finset.univ) : 0 ≤ c j * |u j|^p :=
    mul_nonneg (hc j) (Real.rpow_nonneg (abs_nonneg _) p)
  by_cases hz : powerSum p c u = 0
  · rw [hz, mul_zero]
    exact le_antisymm (h k (Finset.mem_univ k))
      ((Finset.single_le_sum h (Finset.mem_univ k)).trans_eq hz)
  · exact div_mul_cancel₀ _ hz

private theorem coeff_shade_measurable (p b : ℝ) (c : Pt d) (k : Fin d) :
    Measurable (uncurry fun (t : ℝ) (u : Pt d) =>
      coeff p c u k * shade p (powerSum p c u) (min 1 (b/t))) := by
  have hm (j : Fin d) : Measurable (fun u : Pt d => c j * |u j|^p) :=
    (measurable_const (a := c j)).mul ((continuous_apply j).abs.measurable.pow_const p)
  have hZ : Measurable (powerSum p c) := Finset.measurable_fun_sum _ fun j _ => hm j
  have hπ : Measurable (fun u => coeff p c u k) := (hm k).div hZ
  have ht : Measurable (fun t : ℝ => min 1 (b/t)) :=
    measurable_const.min (measurable_const.div measurable_id)
  exact (hπ.comp measurable_snd).mul (measurable_const.sub
    ((measurable_const.add ((hZ.comp measurable_snd).mul
      ((ht.comp measurable_fst).pow_const p))).pow_const (-gamma p)))

/-- The full unit-line baseline is exactly qMean times the square
of the original base length, including b=0 and vanishing coefficients. -/
theorem base_tax (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) (hb : 0 ≤ b) :
    IntegrableOn (baseTax p c k b) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), baseTax p c k b t) = qMean p c k * b^2 := by
  let F := fun (t : ℝ) (u : Pt d) => coeff p c u k * shade p (powerSum p c u) (min 1 (b/t))
  have hpos (t : ℝ) (ht : 0 < t) (u : Pt d) : 0 ≤ F t u :=
    mul_nonneg (div_nonneg (mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) _))
      (powerSum_nonneg p hc u))
      (shade_nonneg hp (powerSum_nonneg p hc u) (le_min zero_le_one (div_nonneg hb ht.le)))
  have hsum (u : Pt d) :
      (∫ t in Ioi (0:ℝ), F t u) = b * qPart p c u k := by
    unfold F qPart
    rw [integral_const_mul, (shade_base hp (powerSum_nonneg p hc u) hb).2]
    rw [← coeff_power p hc u k]
    ring
  have hprod : Integrable (uncurry F)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (unit d))) := by
    refine (integrable_prod_iff' (coeff_shade_measurable p b c k).aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with u
      exact (shade_base hp (powerSum_nonneg p hc u) hb).1.const_mul (coeff p c u k)
    · refine ((qPart_integrable hp hc k).const_mul b).congr ?_
      filter_upwards with u
      change b * qPart p c u k = ∫ t in Ioi (0:ℝ), ‖F t u‖
      rw [← hsum]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      change F t u = ‖F t u‖
      rw [Real.norm_eq_abs, abs_of_nonneg (hpos t ht u)]
  refine ⟨hprod.integral_prod_left.const_mul b, ?_⟩
  change (∫ t in Ioi (0:ℝ), b * ∫ u in unit d, F t u) = _
  rw [integral_const_mul, integral_integral_swap hprod]
  simp_rw [hsum]
  rw [integral_const_mul, qMean]
  ring

end JointEntropy.Grid

