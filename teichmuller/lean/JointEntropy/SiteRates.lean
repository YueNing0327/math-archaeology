import JointEntropy.SiteDefs
import JointEntropy.SiteRatesScalar

/-! The common coefficients of the moving cube in rank-chain §2. The
normalized rate is defined by an integral also at u = 0, without division. -/
namespace JointEntropy.Grid.Site
open MeasureTheory Set Real

variable {d : ℕ} {p u : ℝ} {c : Pt d}

theorem coeffs_nn (p : ℝ) (hc : 0 ≤ c) (hu : 0 ≤ u) : 0 ≤ coeffs p c u :=
  fun j => mul_nonneg (hc j) (rpow_nonneg hu p)

theorem powerSum_coeffs (p : ℝ) (c : Pt d) (u : ℝ) (x : Pt d) :
    powerSum p (coeffs p c u) x = u^p * powerSum p c x := by
  rw [powerSum, powerSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coeffs]; ring

theorem unitRate_eq (hp : 1 < p) (c : Pt d) (j : Fin d) (hu : 0 ≤ u) :
    u * unitRate p c j u = qMean p (coeffs p c u) j := by
  have h : u*u^(p-1) = u^p := by
    calc
      _ = u^(1:ℝ)*u^(p-1) := by rw [rpow_one]
      _ = u^p := by rw [← rpow_add' hu (by linarith only [hp]), show 1+(p-1) = p by ring]
  rw [unitRate, qMean, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change u*(c j*u^(p-1)*|x j|^p*disc p (powerSum p (coeffs p c u) x)) =
    c j*u^p*|x j|^p*disc p (powerSum p (coeffs p c u) x)
  rw [← h]
  ring

theorem unitRate_nonneg (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) (hu : 0 ≤ u) :
    0 ≤ unitRate p c j u := by
  rcases hu.eq_or_lt with rfl|hu
  · simp [unitRate, zero_rpow (sub_pos.mpr hp).ne']
  · exact integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (mul_nonneg (hc j) (rpow_nonneg hu.le _))
        (rpow_nonneg (abs_nonneg _) _)) (rpow_nonneg
          (add_nonneg zero_le_one (powerSum_nonneg p (coeffs_nn p hc hu.le) x)) _)

theorem unitRate_mono (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    MonotoneOn (unitRate p c j) (Ici 0) := by
  have hi (t : ℝ) (ht : 0 ≤ t) : IntegrableOn
      (fun x : Pt d => c j * t^(p-1) * |x j|^p * disc p (powerSum p (coeffs p c t) x))
      (unit d) :=
    unit_integrable ((continuous_const.mul ((continuous_apply j).abs.rpow_const
      (fun _ => Or.inr (zero_lt_one.trans hp).le))).mul
        (disc_power_continuous hp (coeffs_nn p hc ht)))
  intro t ht v hv htv
  refine integral_mono (hi t ht) (hi v hv) fun x => ?_
  have h := disc_rate_mono hp (powerSum_nonneg p hc x) ht hv htv
  have hn : 0 ≤ c j * |x j|^p := mul_nonneg (hc j) (rpow_nonneg (abs_nonneg _) _)
  dsimp only
  rw [powerSum_coeffs, powerSum_coeffs]
  convert mul_le_mul_of_nonneg_left h hn using 1 <;> ring

/-- Extend the parameter by absolute value. This keeps the discount
strictly away from its singularity on every compact parameter interval. -/
private theorem unit_average {f : ℝ → Pt d → ℝ}
    (hf : Continuous (fun z : ℝ × Pt d => f |z.1| z.2)) :
    ContinuousOn (fun t => ∫ x in unit d, f t x) (Icc (0:ℝ) 1) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := volume.restrict (unit d)) (f := fun t x => f |t| x)
    hf (isCompact_Icc (a := (0:Pt d)) (b := 1))
  have he : (volume.restrict (unit d)).restrict (Icc 0 1) = volume.restrict (unit d) :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_restrict_mem (unit_measurable d)).mono fun _ h => unit_sub d h)
  rw [he] at hc
  exact hc.continuousOn.congr fun t ht => by dsimp only; rw [abs_of_nonneg ht.1]

private theorem disc_scaled_cont (hp : 1 < p) (hc : 0 ≤ c) :
    Continuous (fun z : ℝ × Pt d => disc p (powerSum p (coeffs p c |z.1|) z.2)) := by
  simp only [powerSum_coeffs, disc]
  refine (continuous_const.add ((continuous_fst.abs.rpow_const
    (fun _ => Or.inr (zero_lt_one.trans hp).le)).mul
      ((powerSum_continuous hp c).comp continuous_snd))).rpow_const fun z => Or.inl ?_
  exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg
    (rpow_nonneg (abs_nonneg z.1) _) (powerSum_nonneg p hc z.2))).ne'

theorem unitRate_cont (hp : 1 < p) (hc : 0 ≤ c) (j : Fin d) :
    ContinuousOn (unitRate p c j) (Icc 0 1) := by
  unfold unitRate
  apply unit_average
  exact ((continuous_const.mul (continuous_fst.abs.rpow_const
    (fun _ => Or.inr (sub_nonneg.mpr hp.le)))).mul
      (((continuous_apply j).comp continuous_snd).abs.rpow_const
        (fun _ => Or.inr (zero_lt_one.trans hp).le))).mul (disc_scaled_cont hp hc)

theorem base_cont (hp : 1 < p) (hc : 0 ≤ c) : ContinuousOn (base p c) (Icc 0 1) := by
  unfold base gMean
  apply unit_average
  exact disc_scaled_cont hp hc

end JointEntropy.Grid.Site
