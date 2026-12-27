import JointEntropy.Rectangle
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
The scalar rectangular test has an attained threshold in every dimension
n ≥ 3. We use universal witnesses: p = 2 passes, while at p = 64 the single
width v = 1/16 fails. No extremizing width is required.
-/

open Set JointEntropy
namespace Teichmuller

variable {n : ℕ} {p r v : ℝ}

/-- The log tangent gives a dimension-free lower estimate for either branch. -/
private theorem log_le_rect_term {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    Real.log x ≤ m*(x^(1/m)-1) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1/m))
  rw [Real.log_rpow hx, one_div, inv_mul_le_iff₀ hm, ← one_div] at h
  exact h

theorem rectCap_lower (hn : 3 ≤ n) (hv : v ∈ Ioc (0:ℝ) 1) :
    1-v ≤ rectCap n v := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hv0 := hv.1
  have hlog := Real.log_le_sub_one_of_pos hv0
  have htwo : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  unfold rectCap
  dsimp only
  split
  · have h := log_le_rect_term (x := 4/v) (m := (n:ℝ)-1)
      (by positivity) (by linarith only [hn'])
    rw [Real.log_div (by norm_num) hv0.ne', show (4:ℝ) = 2^2 by norm_num,
        Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, hlog, htwo]
  · have h := log_le_rect_term (x := 2/v) (m := (n:ℝ)-1-1)
      (by positivity) (by linarith only [hn'])
    rw [Real.log_div (by norm_num) hv0.ne'] at h
    linarith only [h, hlog, htwo]

theorem rect_two (hn : 3 ≤ n) : RectTest n 2 := by
  refine ⟨by norm_num, fun v hv ↦ le_trans ?_ (rectCap_lower hn hv)⟩
  have hv0 := hv.1
  unfold heightFactor
  rw [Real.rpow_two]
  field_simp
  linarith only [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv.2)]

/-- For any m ≥ 2, Bernoulli with exponent 2/m bounds the term for x ≤ 64
by its value at m = 2, x = 64. -/
private theorem rect_term_le {x m : ℝ} (hx : x ∈ Icc (0:ℝ) 64) (hm : 2 ≤ m) :
    m*(x^(1/m)-1) ≤ 14 := by
  have hm0 : 0 < m := by linarith
  have h := rpow_one_add_le_one_add_mul_self (s := 7) (by norm_num)
    (p := 2/m) (by positivity) ((div_le_one hm0).mpr hm)
  have heq : (64:ℝ)^(1/m) = (1+7:ℝ)^(2/m) := by
    rw [show 2/m = (2:ℝ)*(1/m) by ring, Real.rpow_mul (by norm_num)]
    norm_num
  have hle := Real.rpow_le_rpow hx.1 hx.2 (by positivity : (0:ℝ) ≤ 1/m)
  rw [heq] at hle
  have bound := mul_le_mul_of_nonneg_left (hle.trans h) hm0.le
  field_simp at bound
  linarith only [bound]

theorem rectCap_witness (hn : 3 ≤ n) : rectCap n (1/16) ≤ 14 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  unfold rectCap
  dsimp only
  split
  · exact (sub_le_self _ zero_le_one).trans (rect_term_le (by norm_num) (by linarith))
  · rename_i h
    have hm : 2 ≤ (n:ℝ)-1-1 := by
      by_contra! hsmall
      apply h
      calc
        (1:ℝ)/16 ≤ 2^(-1:ℝ) := by norm_num
        _ ≤ 2^(2-((n:ℝ)-1)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact rect_term_le (by norm_num) hm

theorem heightFactor_mono (hp : 1 ≤ p) (hpr : p ≤ r) (hv : v ∈ Ioc (0:ℝ) 1) :
    heightFactor p v ≤ heightFactor r v := by
  have hp0 := zero_lt_one.trans_le hp
  have hr0 := hp0.trans_le hpr
  have hv1 := sub_nonneg.mpr hv.2
  have h' := sub_le_self (1:ℝ) hv.1.le
  exact mul_le_mul
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le hp0 hpr) 1)
        hv1) hv.1.le)
    (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge' hv1 h' hp0.le hpr) 1)
    (sub_nonneg.mpr (Real.rpow_le_one hv1 h' hp0.le))
    (div_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hr0).mpr (hp.trans hpr))) hv1)
      hv.1.le)

theorem RectTest.down (hr : RectTest n r) (hp : 1 ≤ p) (hpr : p ≤ r) :
    RectTest n p :=
  ⟨hp, fun v hv ↦ (heightFactor_mono hp hpr hv).trans (hr.2 v hv)⟩

theorem RectTest.lt_sixty_four (h : RectTest n p) (hn : 3 ≤ n) : p < 64 := by
  by_contra! hge
  have fail : 14 < heightFactor 64 (1/16) := by norm_num [heightFactor]
  exact fail.not_ge
    (((h.down (by norm_num) hge).2 _ (by norm_num)).trans (rectCap_witness hn))

/-- Continuity includes v = 1 since the exponent is strictly positive. -/
theorem heightFactor_continuousOn (v : ℝ) :
    ContinuousOn (fun p ↦ heightFactor p v) (Ici 1) := by
  have hpos : ∀ p ∈ Ici (1:ℝ), 0 < p := fun _ h ↦ zero_lt_one.trans_le h
  have hdiv : ContinuousOn (fun p : ℝ ↦ 1/p) (Ici 1) :=
    continuousOn_const.div continuousOn_id (fun p hp ↦ (hpos p hp).ne')
  have hpow : ContinuousOn (fun p : ℝ ↦ (1-v)^p) (Ici 1) :=
    continuousOn_const.rpow continuousOn_id (fun p hp ↦ Or.inr (hpos p hp))
  exact (((continuousOn_const.sub hdiv).mul_const (1-v)).div_const v).mul
    (continuousOn_const.sub hpow)

theorem rect_closed (n : ℕ) : IsClosed {p | RectTest n p} := by
  have heq : {p | RectTest n p} =
      ⋂ v ∈ Ioc (0:ℝ) 1, {p ∈ Ici 1 | heightFactor p v ≤ rectCap n v} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_Ici, RectTest]
    exact ⟨fun h v hv ↦ ⟨h.1, h.2 v hv⟩,
      fun h ↦ ⟨(h 1 (by norm_num)).1, fun v hv ↦ (h v hv).2⟩⟩
  rw [heq]
  exact isClosed_biInter fun v _ ↦
    isClosed_Ici.isClosed_le (heightFactor_continuousOn v) continuousOn_const

/-- The real supremum in R is attained and is not a junk value. -/
theorem rect_greatest (hn : 3 ≤ n) : IsGreatest {p | RectTest n p} (R n) :=
  (rect_closed n).isGreatest_csSup ⟨2, rect_two hn⟩
    ⟨64, fun _ hp ↦ (RectTest.lt_sixty_four hp hn).le⟩

theorem rect_iff (hn : 3 ≤ n) (hp : 1 ≤ p) : RectTest n p ↔ p ≤ R n :=
  ⟨fun h ↦ (rect_greatest hn).2 h, fun h ↦ RectTest.down (rect_greatest hn).1 hp h⟩

theorem rect_bounds (hn : 3 ≤ n) : R n ∈ Ico (2:ℝ) 64 :=
  ⟨(rect_greatest hn).2 (rect_two hn), RectTest.lt_sixty_four (rect_greatest hn).1 hn⟩

end Teichmuller
