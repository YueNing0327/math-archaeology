import JointEntropy.PositivePrice
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Quadratic dual price in seven-normal.md §1 and seven-rebate.md.
The clipped optimizer gives B and B' simultaneously; no differentiability
of the optimizer at the two junctions is required. -/
noncomputable section
namespace JointEntropy
open Set

def negativeSlope (q t₀ l t : ℝ) : ℝ := min q (max ((t-t₀)/l) 0)

def negativePrice (q t₀ l t : ℝ) : ℝ :=
  let s := negativeSlope q t₀ l t
  s*(t-t₀) - l*s^2/2

variable {q t₀ l a t u F r : ℝ}

theorem negativeSlope_mem (hq : 0 ≤ q) (t₀ l t : ℝ) : negativeSlope q t₀ l t ∈ Icc 0 q :=
  ⟨le_min hq (le_max_right _ _), min_le_left _ _⟩

theorem negativeSlope_continuous (q t₀ l : ℝ) : Continuous (negativeSlope q t₀ l) := by
  unfold negativeSlope
  fun_prop

theorem negativeSlope_mono (hl : 0 < l) (q t₀ : ℝ) : Monotone (negativeSlope q t₀ l) := by
  intro t u htu
  exact min_le_min le_rfl
    (max_le_max (div_le_div_of_nonneg_right (sub_le_sub htu le_rfl) hl.le) le_rfl)

theorem negativePrice_affine_le (hl : 0 < l) (ha : a ∈ Icc 0 q) (t₀ t : ℝ) :
    a*(t-t₀) - l*a^2/2 ≤ negativePrice q t₀ l t := by
  let s := negativeSlope q t₀ l t
  have h : 0 ≤ (s-a)*(t-t₀-l*s) := by
    have hq := ha.1.trans ha.2
    dsimp only [s, negativeSlope]
    rcases le_total (t-t₀) 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h hl.le), min_eq_right hq, mul_zero,
        sub_zero]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha.1) h
    rw [max_eq_left (div_nonneg h hl.le)]
    rcases le_total q ((t-t₀)/l) with hq' | hq'
    · rw [min_eq_left hq']
      exact mul_nonneg (sub_nonneg.mpr ha.2)
        (sub_nonneg.mpr (by rw [mul_comm]; exact (le_div_iff₀ hl).mp hq'))
    · rw [min_eq_right hq', mul_div_cancel₀ _ hl.ne', sub_self, mul_zero]
  change _ ≤ s*(t-t₀) - l*s^2/2
  linarith only [h, mul_nonneg hl.le (sq_nonneg (s-a))]

theorem negativePrice_attained (hq : 0 ≤ q) (t₀ l t : ℝ) :
    ∃ a ∈ Icc 0 q, negativePrice q t₀ l t = a*(t-t₀) - l*a^2/2 :=
  ⟨_, negativeSlope_mem hq t₀ l t, rfl⟩

theorem negativePrice_nonneg (hq : 0 ≤ q) (hl : 0 < l) (t₀ t : ℝ) :
    0 ≤ negativePrice q t₀ l t := by
  simpa using negativePrice_affine_le hl (a := 0) ⟨le_rfl, hq⟩ t₀ t

theorem negativePrice_eq_zero (hq : 0 ≤ q) (hl : 0 < l) (ht : t ≤ t₀) :
    negativePrice q t₀ l t = 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hl.le
  simp [negativePrice, negativeSlope, max_eq_right h, min_eq_right hq]

theorem negativePrice_of_nonpos (hq : 0 ≤ q) (hl : 0 < l) (ht₀ : 0 ≤ t₀) (ht : t ≤ 0) :
    negativePrice q t₀ l t = 0 := negativePrice_eq_zero hq hl (ht.trans ht₀)

theorem negativePrice_support (hq : 0 ≤ q) (hl : 0 < l) (t₀ t u : ℝ) :
    negativeSlope q t₀ l t * (u-t) ≤ negativePrice q t₀ l u - negativePrice q t₀ l t := by
  have h := negativePrice_affine_le hl (negativeSlope_mem hq t₀ l t) t₀ u
  dsimp only [negativePrice] at h ⊢
  linarith only [h]

theorem negativePrice_convex (hq : 0 ≤ q) (hl : 0 < l) (t₀ : ℝ) :
    ConvexOn ℝ univ (negativePrice q t₀ l) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ b c hb hc hbc
  simp only [smul_eq_mul]
  obtain ⟨a, ha, h⟩ := negativePrice_attained hq t₀ l (b*x + c*y)
  rw [h]
  linarith only [mul_le_mul_of_nonneg_left (negativePrice_affine_le hl ha t₀ x) hb,
    mul_le_mul_of_nonneg_left (negativePrice_affine_le hl ha t₀ y) hc,
    congrArg (fun z ↦ z*(a*t₀+l*a^2/2)) hbc]

theorem negativePrice_mono (hq : 0 ≤ q) (hl : 0 < l) (t₀ : ℝ) :
    Monotone (negativePrice q t₀ l) := by
  intro t u htu
  exact sub_nonneg.mp ((mul_nonneg (negativeSlope_mem hq t₀ l t).1 (sub_nonneg.mpr htu)).trans
    (negativePrice_support hq hl t₀ t u))

theorem negativePrice_slope_le (hq : 0 ≤ q) (hl : 0 < l) (t₀ : ℝ) (htu : t ≤ u) :
    negativePrice q t₀ l u - negativePrice q t₀ l t ≤ q*(u-t) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (negativeSlope_mem hq t₀ l u).2
    (sub_nonneg.mpr htu))
  linarith only [negativePrice_support hq hl t₀ u t]

theorem negativePrice_hasDerivAt (hq : 0 ≤ q) (hl : 0 < l) (t₀ t : ℝ) :
    HasDerivAt (negativePrice q t₀ l) (negativeSlope q t₀ l t) t :=
  hasDerivAt_of_supporting_slopes (negativeSlope_continuous q t₀ l)
    (negativePrice_support hq hl t₀) t

theorem negativePrice_contDiff (hq : 0 ≤ q) (hl : 0 < l) (t₀ : ℝ) :
    ContDiff ℝ 1 (negativePrice q t₀ l) := by
  refine contDiff_one_iff_deriv.mpr
    ⟨fun t => (negativePrice_hasDerivAt hq hl t₀ t).differentiableAt, ?_⟩
  rw [show deriv (negativePrice q t₀ l) = negativeSlope q t₀ l from
    funext fun t => (negativePrice_hasDerivAt hq hl t₀ t).deriv]
  exact negativeSlope_continuous q t₀ l

theorem negativePrice_continuous (hq : 0 ≤ q) (hl : 0 < l) (t₀ : ℝ) :
    Continuous (negativePrice q t₀ l) := (negativePrice_contDiff hq hl t₀).continuous

/-- Dual comparison (3), for any strictly positive number of positive steps r. -/
theorem negativePrice_cycle (hq : q ∈ Icc 0 (F-1)) (_hl : 0 < l) (hr : 0 < r)
    (h : ∀ a ∈ Ioc 0 q, r*((1+a)*Real.log (1+a)-a) ≤ a*t₀+l*a^2/2) (t : ℝ) :
    negativePrice q t₀ l t ≤ r * positivePrice F (t/r) := by
  obtain ⟨a, ha, he⟩ := negativePrice_attained hq.1 t₀ l t
  rw [he]
  rcases ha.1.eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, sub_zero]
    exact mul_nonneg hr.le (positivePrice_nonneg (by linarith [hq.1, hq.2]) _)
  have hp := positivePrice_affine_le (F := F) ⟨h0.le, ha.2.trans hq.2⟩ (t/r)
  have hd := mul_le_mul_of_nonneg_left hp hr.le
  rw [mul_sub, mul_left_comm r a, mul_div_cancel₀ _ hr.ne'] at hd
  linarith only [hd, h a ⟨h0, ha.2⟩]

/-- At z = 1 we do not evaluate log (1-z). -/
private theorem exp_affine_reverse {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (t : ℝ) :
    (1-z)*(1-t+z) ≤ Real.exp (-t) := by
  rcases hz.2.eq_or_lt with h | h
  · simpa [h] using (Real.exp_pos (-t)).le
  have hz' := sub_pos.mpr h
  have he := Real.add_one_le_exp (-t - Real.log (1-z))
  rw [Real.exp_sub, Real.exp_log hz', le_div_iff₀ hz'] at he
  have hlog : Real.log (1-z) ≤ -z := by linarith only [Real.log_le_sub_one_of_pos hz']
  linarith only [he, mul_le_mul_of_nonneg_right hlog hz'.le]

/-- Stronger than the endpoint test in lower.md §3: compare each line
separately using z = a / M. It suffices to have M * l ≥ 2 and t₀ ≥ 0. -/
theorem negativePrice_exp_bound {M : ℝ} (hq : q ∈ Icc 0 M) (ht₀ : 0 ≤ t₀)
    (hM : 0 < M) (hl : 2 ≤ M*l) (t : ℝ) :
    negativePrice q t₀ l t ≤ M*(t-1+Real.exp (-t)) := by
  obtain ⟨a, ha, he⟩ := negativePrice_attained hq.1 t₀ l t
  let z := a/M
  have hz : z ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha.1 hM.le,
    (div_le_one hM).mpr (ha.2.trans hq.2)⟩
  have hza : M*z = a := mul_div_cancel₀ _ hM.ne'
  rw [he, ← hza]
  linarith only [mul_le_mul_of_nonneg_left (exp_affine_reverse hz t) hM.le,
    mul_le_mul_of_nonneg_right hl (mul_nonneg hM.le (sq_nonneg z)),
    mul_nonneg (mul_nonneg hM.le hz.1) ht₀]

theorem negativePrice_seven_le (hq : q ∈ Icc (0.774 : ℝ) 0.776) (ht₀ : 0.284 ≤ t₀)
    (t : ℝ) : negativePrice q t₀ 3.32 t ≤ 0.776*(t-1+Real.exp (-t)) :=
  negativePrice_exp_bound ⟨by linarith [hq.1], hq.2⟩ (by linarith) (by norm_num)
    (by norm_num) t

/-- seven-normal.md (2), including T(0) = 0. -/
def sevenThreshold (a : ℝ) : ℝ := 5*((1+a)*Real.log (1+a)-a)/a - 3.32*a/2

@[simp] theorem sevenThreshold_zero : sevenThreshold 0 = 0 := by simp [sevenThreshold]

/-- Outward log bounds for the entire rebate range, slightly wider than
the actual contact interval. Both use finite rational Taylor estimates. -/
private theorem seven_log_lower : (0.573236:ℝ) < Real.log (1+0.774) := by
  apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 1+0.774)).mpr
  refine lt_of_le_of_lt (Real.exp_bound' (by norm_num) (by norm_num) (n := 9) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem seven_log_upper : Real.log (1+0.776) < (0.574367:ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 1+0.776)).mpr
  refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- This gap first increases and then decreases. We only need its endpoint
values: nonnegativity is equivalent to T'(a) ≥ .01405 for a > 0. -/
private theorem seven_log_gap (ha : a ∈ Icc (0:ℝ) 0.776) :
    Real.log (1+a) ≤ a - 0.33481*a^2 := by
  let f := fun x : ℝ => x - 0.33481*x^2 - Real.log (1+x)
  let f' := fun x : ℝ => x*(1-0.66962*(1+x))/(1+x)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (f' x) x := by
    have hp : 0 < 1+x := by positivity
    have h := hasDerivAt_id' x
    have hl := (h.const_add 1).log hp.ne'
    convert (h.sub ((h.pow 2).const_mul 0.33481)).sub hl using 1
    unfold f'
    field_simp
    ring
  apply sub_nonneg.mp
  change 0 ≤ f a
  rcases le_total (0.66962*(1+a)) 1 with h | h
  · have hm : MonotoneOn f (Icc 0 a) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
        (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      · exact fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt
      · intro x hx
        have hxa := interior_subset hx
        exact div_nonneg (mul_nonneg hxa.1 (by linarith [hxa.2])) (by linarith [hxa.1])
    simpa [f] using hm (left_mem_Icc.mpr ha.1) (right_mem_Icc.mpr ha.1) ha.1
  · have hm : AntitoneOn f (Icc a 0.776) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc _ _)
        (fun x hx => (hd x (ha.1.trans hx.1)).continuousAt.continuousWithinAt)
      · exact fun x hx => (hd x (ha.1.trans (interior_subset hx).1)).hasDerivWithinAt
      · intro x hx
        have hxa := interior_subset hx
        have hx0 := ha.1.trans hxa.1
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hx0 (by linarith [hxa.1])) (by linarith)
    have he : 0 ≤ f 0.776 := by unfold f; linarith only [seven_log_upper]
    exact he.trans (hm (left_mem_Icc.mpr ha.2) (right_mem_Icc.mpr ha.2) ha.2)

theorem sevenThreshold_hasDerivAt (ha : 0 < a) :
    HasDerivAt sevenThreshold ((5*(a-Real.log (1+a)) - 1.66*a^2) / a^2) a := by
  have hp : 0 < 1+a := by positivity
  have h := hasDerivAt_id' a
  have h1 := h.const_add 1
  have hd := (((h1.mul (h1.log hp.ne')).sub h).const_mul 5).div h ha.ne'
  convert hd.sub ((h.const_mul 3.32).div_const 2) using 1
  · rfl
  · simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring

theorem sevenThreshold_deriv_lower (ha : a ∈ Ioc (0:ℝ) 0.776) :
    0.014 < deriv sevenThreshold a := by
  rw [(sevenThreshold_hasDerivAt ha.1).deriv, lt_div_iff₀ (pow_pos ha.1 2)]
  linarith only [seven_log_gap (Ioc_subset_Icc_self ha), pow_pos ha.1 2]

theorem sevenThreshold_strictMono : StrictMonoOn sevenThreshold (Ioc (0:ℝ) 0.776) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx => (sevenThreshold_hasDerivAt hx.1).continuousAt.continuousWithinAt)
  exact fun x hx => lt_trans (by norm_num) (sevenThreshold_deriv_lower (interior_subset hx))

theorem sevenThreshold_mono : MonotoneOn sevenThreshold (Ioc (0:ℝ) 0.776) :=
  sevenThreshold_strictMono.monotoneOn

theorem sevenThreshold_bounds (hq : q ∈ Icc (0.774:ℝ) 0.776) :
    sevenThreshold q ∈ Ioo (0.2844:ℝ) 0.2845 := by
  have hq' : q ∈ Ioc (0:ℝ) 0.776 := ⟨by linarith [hq.1], hq.2⟩
  constructor
  · refine lt_of_lt_of_le ?_ (sevenThreshold_mono (by norm_num) hq' hq.1)
    unfold sevenThreshold
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by norm_num : (0:ℝ) < 0.774)]
    linarith only [seven_log_lower]
  · refine lt_of_le_of_lt (sevenThreshold_mono hq' (by norm_num) hq.2) ?_
    unfold sevenThreshold
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num : (0:ℝ) < 0.776)]
    linarith only [seven_log_upper]

/-- Covers the contact price (equality in ht) and the provisional price.
No monotonicity or numerical certificate is assumed. -/
theorem negativePrice_cycle_seven (hq : q ∈ Icc (0:ℝ) 0.776) (ht : sevenThreshold q ≤ t₀)
    (t : ℝ) : negativePrice q t₀ 3.32 t ≤ 5*positivePrice 1.776 (t/5) := by
  refine negativePrice_cycle ⟨hq.1, by linarith [hq.2]⟩ (by norm_num) (by norm_num) ?_ t
  intro a ha
  have h := (sevenThreshold_mono ⟨ha.1, ha.2.trans hq.2⟩ ⟨ha.1.trans_le ha.2, hq.2⟩ ha.2).trans ht
  rw [sevenThreshold, sub_le_iff_le_add, div_le_iff₀ ha.1] at h
  linarith only [h]

/-- The other exponential bound used in seven-rebate.md §1. For l ≥ 2,
log(1+a) ≤ a already controls every line, without an interval restriction on q. -/
theorem negativePrice_le_exp (hq : 0 ≤ q) (ht₀ : 0 ≤ t₀) (hl : 2 ≤ l) (t : ℝ) :
    negativePrice q t₀ l t ≤ Real.exp t - 1 - t := by
  obtain ⟨a, ha, he⟩ := negativePrice_attained hq t₀ l t
  have hp : 0 < 1+a := by linarith [ha.1]
  have hcost := Real.log_le_sub_one_of_pos hp
  have h : a ∈ Icc 0 (1+q-1) := by simpa using ha
  rw [he]
  apply le_trans _ ((positivePrice_affine_le h t).trans
    (positivePrice_le_exp (by linarith : 1 ≤ 1+q) t))
  linarith only [mul_nonneg ha.1 ht₀, mul_le_mul_of_nonneg_left hcost hp.le,
    mul_le_mul_of_nonneg_right hl (sq_nonneg a)]

end JointEntropy
end
