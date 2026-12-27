import JointEntropy.GridNormalDefs
import JointEntropy.GridResample

/-! Loss is allocated proportionally to the power contributions. At zero total
power every share vanishes. Bernoulli's inequality controls each normalized
share by the corresponding marginal before averaging on the cube. -/

open MeasureTheory Set
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ} {c : Pt d}

theorem gamma_pos (hp : 1 < p) : 0 < gamma p :=
  sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)

private theorem total_nonneg (p : ℝ) (hc : 0 ≤ c) (x : Pt d) : 0 ≤ powerSum p c x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem contribution_continuous (hp : 1 < p) (c : Pt d) (k : Fin d) :
    Continuous (fun x : Pt d => c k * |x k|^p) :=
  continuous_const.mul ((continuous_apply k).abs.rpow_const fun _ =>
    Or.inr (zero_lt_one.trans hp).le)

private theorem total_continuous (hp : 1 < p) (c : Pt d) : Continuous (powerSum p c) :=
  continuous_finsetSum _ fun k _ => contribution_continuous hp c k

private theorem discount_continuous (hp : 1 < p) (hc : 0 ≤ c) :
    Continuous (fun x => disc p (powerSum p c x)) :=
  (continuous_const.add (total_continuous hp c)).rpow_const fun x =>
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (total_nonneg p hc x)).ne'

private theorem discount_bounds (hp : 1 < p) {s : ℝ} (hs : 0 ≤ s) :
    1 - disc p s ∈ Icc 0 (gamma p * s * disc p s) := by
  have hg := gamma_pos hp
  have hg' : gamma p ≤ 1 :=
    sub_le_self _ (div_nonneg zero_le_one (zero_lt_one.trans hp).le)
  refine ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right hs) (neg_nonpos.mpr hg.le)), ?_⟩
  have h0 : 0 < 1+s := add_pos_of_pos_of_nonneg zero_lt_one hs
  have h := rpow_one_add_le_one_add_mul_self (neg_one_lt_zero.le.trans hs) hg.le hg'
  have h' := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr
    (Real.rpow_nonneg h0.le (gamma p)))
  rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos h0 _).ne', add_mul, one_mul] at h'
  rw [disc, Real.rpow_neg h0.le]
  exact sub_le_iff_le_add'.mpr h'

theorem share_sum (hp : 1 < p) (hc : 0 ≤ c) (x : Pt d) :
    ∑ k, share p c x k = loss p c x := by
  simp only [share, ← Finset.sum_mul, ← Finset.sum_div]
  change powerSum p c x / powerSum p c x * loss p c x = _
  rcases (total_nonneg p hc x).eq_or_lt with h | h
  · have hb := discount_bounds hp (total_nonneg p hc x)
    rw [← h, mul_zero, zero_mul] at hb
    have he : loss p c x = 0 := by
      rw [loss, ← h]
      exact le_antisymm hb.2 hb.1
    rw [he, mul_zero]
  · rw [div_self h.ne', one_mul]

theorem share_bounds (hp : 1 < p) (hc : 0 ≤ c) (x : Pt d) (k : Fin d) :
    share p c x k ∈ Icc 0 (gamma p * qPart p c x k) := by
  have hs := total_nonneg p hc x
  have hk : 0 ≤ c k * |x k|^p := mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) _)
  have hb := discount_bounds hp hs
  have ha := div_nonneg hk hs
  refine ⟨mul_nonneg ha hb.1, (mul_le_mul_of_nonneg_left hb.2 ha).trans ?_⟩
  unfold qPart
  rcases hs.eq_or_lt with h | h
  · rw [← h, div_zero, zero_mul]
    exact mul_nonneg (gamma_pos hp).le (mul_nonneg hk (Real.rpow_nonneg (by norm_num) _))
  · exact le_of_eq (by field_simp)

theorem qPart_integrable (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) :
    IntegrableOn (fun x => qPart p c x k) (unit d) :=
  unit_integrable ((contribution_continuous hp c k).mul (discount_continuous hp hc))

theorem share_integrable (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) :
    IntegrableOn (fun x => share p c x k) (unit d) := by
  have hm : Measurable (fun x => share p c x k) :=
    ((contribution_continuous hp c k).measurable.div (total_continuous hp c).measurable).mul
      (measurable_const.sub (discount_continuous hp hc).measurable)
  refine ((qPart_integrable hp hc k).const_mul (gamma p)).mono'
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (share_bounds hp hc x k).1]
  exact (share_bounds hp hc x k).2

theorem qHat_bounds (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) :
    qHat p c k ∈ Icc 0 (qMean p c k) := by
  have hg := gamma_pos hp
  refine ⟨div_nonneg (integral_nonneg fun x => (share_bounds hp hc x k).1) hg.le, ?_⟩
  rw [qHat, div_le_iff₀ hg, mul_comm, qMean, ← integral_const_mul]
  exact integral_mono (share_integrable hp hc k) ((qPart_integrable hp hc k).const_mul _)
    fun x => (share_bounds hp hc x k).2

theorem loss_avg (hp : 1 < p) (hc : 0 ≤ c) :
    (∫ u in unit d, loss p c u) = ∑ k, gamma p * qHat p c k := by
  simp_rw [← share_sum hp hc, qHat, mul_div_cancel₀ _ (gamma_pos hp).ne']
  exact integral_finsetSum _ fun k _ => share_integrable hp hc k

theorem loss_mean (hp : 1 < p) (hc : 0 ≤ c) :
    (∫ u in unit d, loss p c u) = 1 - gMean p c := by
  unfold loss gMean
  rw [integral_sub (unit_integrable (continuous_const (y := (1:ℝ))))
    (unit_integrable (discount_continuous hp hc)), setIntegral_const]
  simp [Measure.real, unit_volume]

end JointEntropy.Grid

