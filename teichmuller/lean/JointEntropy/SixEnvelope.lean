import JointEntropy.SixCycles
import JointEntropy.SixSplice

/-! The exact dual envelope in six-normal.md §1 (1) and the concrete
negative price of §2. All constants are interpreted in ℝ. -/
noncomputable section
namespace JointEntropy
open Set

def sixTransition : ℝ := 5 * Real.log (1 + 1.04715) - Real.log 2

def sixLine (a t : ℝ) := a*t - 4*((1+a)*Real.log (1+a)-a) - returnDual a

def sixEnvelope (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 4*Real.log 2 then 4*(Real.exp (t/4)-1) - t
  else if t ≤ sixTransition then 5*(Real.exp ((t+Real.log 2)/5)-1) - 1 - t
  else sixLine 1.04715 t

def sixEnvelopeSlope (t : ℝ) : ℝ :=
  min 1.04715 (max 0 (Real.exp (min (t/4) ((t+Real.log 2)/5)) - 1))

theorem sixTransition_lower : 4*Real.log 2 < sixTransition := by
  unfold sixTransition
  linarith only [Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < (1+1.04715))]

variable {a t : ℝ}

private theorem sixLine_upper_short (ha : a ∈ Icc (0:ℝ) 1.04715) (t : ℝ) :
    sixLine a t ≤ 4*(Real.exp (t/4)-1) - t := by
  have ha' : a ∈ Icc 0 ((2.0472:ℝ)-1) := ⟨ha.1, by linarith only [ha.2]⟩
  have hu := (positivePrice_affine_le ha' (t/4)).trans
    (positivePrice_le_exp (by norm_num) _)
  unfold sixLine
  linarith only [hu, returnDual_nonneg ha.1]

private theorem sixLine_upper_middle (ha : a ∈ Icc (0:ℝ) 1.04715)
    (ht : 4*Real.log 2 ≤ t) :
    sixLine a t ≤ 5*(Real.exp ((t+Real.log 2)/5)-1) - 1 - t := by
  let w := (t+Real.log 2)/5
  have ha' : a ∈ Icc 0 ((2.0472:ℝ)-1) := ⟨ha.1, by linarith only [ha.2]⟩
  have hw : 0 ≤ w-Real.log 2 := by unfold w; linarith
  have hret := returnDual_bound ha.1 hw
  rw [returnGain, Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2)] at hret
  have hu := (positivePrice_affine_le ha' w).trans (positivePrice_le_exp (by norm_num) _)
  unfold sixLine
  unfold w at *
  linarith only [hu, hret]

private theorem sixLine_eq_middle (ht : 4*Real.log 2 < t) :
    sixLine (Real.exp ((t+Real.log 2)/5) - 1) t =
      5*(Real.exp ((t+Real.log 2)/5)-1) - 1 - t := by
  let w := (t+Real.log 2)/5
  have hw : Real.log 2 < w := by unfold w; linarith
  have h : 1 < Real.exp w - 1 := by
    linarith only [(Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mp hw]
  unfold w at h
  rw [sixLine, returnDual, ite_eq_right (not_le.mpr h), add_sub_cancel, Real.log_exp,
    Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0), Real.log_exp]
  ring

theorem sixLine_le_envelope (ha : a ∈ Icc (0:ℝ) 1.04715) (t : ℝ) :
    sixLine a t ≤ sixEnvelope t := by
  unfold sixEnvelope
  split
  · rename_i ht
    have h := sixLine_upper_short ha 0
    rw [zero_div, Real.exp_zero] at h
    unfold sixLine at *
    linarith only [h, mul_nonpos_of_nonneg_of_nonpos ha.1 ht]
  split
  · exact sixLine_upper_short ha _
  rename_i ht
  split
  · exact sixLine_upper_middle ha (not_le.mp ht).le
  rename_i hu
  have h := sixLine_upper_middle ha sixTransition_lower.le
  rw [← sixLine_eq_middle sixTransition_lower,
    show (sixTransition + Real.log 2)/5 = Real.log (1+1.04715) by unfold sixTransition; ring,
    Real.exp_log (by norm_num : (0:ℝ) < 1+1.04715), add_sub_cancel_left] at h
  unfold sixLine at *
  linarith only [h, mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr (not_le.mp hu).le)]

theorem sixEnvelopeSlope_mem (t : ℝ) : sixEnvelopeSlope t ∈ Icc (0:ℝ) 1.04715 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem sixEnvelopeSlope_first (ht : t ∈ Icc (0:ℝ) (4*Real.log 2)) :
    sixEnvelopeSlope t = Real.exp (t/4) - 1 := by
  have h := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
    (show t/4 ≤ Real.log 2 by linarith [ht.2])
  rw [sixEnvelopeSlope, min_eq_left (show t/4 ≤ (t+Real.log 2)/5 by linarith [ht.2]),
    max_eq_right (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith [ht.1]))),
    min_eq_right (by linarith)]

theorem sixEnvelope_eq_line (t : ℝ) :
    sixEnvelope t = sixLine (sixEnvelopeSlope t) t := by
  unfold sixEnvelope
  split
  · rename_i ht
    have h := Real.exp_le_one_iff.mpr (show min (t/4) ((t+Real.log 2)/5) ≤ 0 from
      (min_le_left _ _).trans (by linarith))
    rw [sixEnvelopeSlope, max_eq_left (sub_nonpos.mpr h), min_eq_right (by norm_num)]
    norm_num [sixLine, returnDual]
  rename_i ht
  split
  · rename_i hu
    have h := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
      (show t/4 ≤ Real.log 2 by linarith)
    rw [sixEnvelopeSlope_first ⟨(not_le.mp ht).le, hu⟩, sixLine, returnDual,
      ite_eq_left (by linarith), add_sub_cancel, Real.log_exp]
    ring
  rename_i hu
  have he := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 2)).mp
    (show Real.log 2 < (t+Real.log 2)/5 by linarith)
  rw [sixEnvelopeSlope, min_eq_right (show (t+Real.log 2)/5 ≤ t/4 by linarith),
    max_eq_right (by linarith)]
  split
  · rename_i h
    unfold sixTransition at h
    have h' := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 1+1.04715)).mp
      (show (t+Real.log 2)/5 ≤ Real.log (1+1.04715) by linarith)
    rw [min_eq_right (by linarith), sixLine_eq_middle (not_le.mp hu)]
  · rename_i h
    unfold sixTransition at h
    have h' := (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 1+1.04715)).mp
      (show Real.log (1+1.04715) < (t+Real.log 2)/5 by linarith)
    rw [min_eq_left (by linarith)]

theorem sixEnvelope_max (t : ℝ) :
    IsGreatest ((fun a => sixLine a t) '' Icc (0:ℝ) 1.04715) (sixEnvelope t) := by
  refine ⟨⟨_, sixEnvelopeSlope_mem t, (sixEnvelope_eq_line t).symm⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact sixLine_le_envelope hb t

theorem sixEnvelope_support (t u : ℝ) :
    sixEnvelopeSlope t * (u-t) ≤ sixEnvelope u - sixEnvelope t := by
  rw [sixEnvelope_eq_line t]
  have h := sixLine_le_envelope (sixEnvelopeSlope_mem t) u
  unfold sixLine at *
  linarith only [h]

theorem sixEnvelope_deriv (t : ℝ) :
    HasDerivAt sixEnvelope (sixEnvelopeSlope t) t :=
  hasDerivAt_of_supporting_slopes (by unfold sixEnvelopeSlope; fun_prop) sixEnvelope_support t

theorem sixEnvelope_convex : ConvexOn ℝ univ sixEnvelope := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ b d hb hd hsum
  simp only [smul_eq_mul]
  have h := congrArg (fun z => z * (sixEnvelope (b*x + d*y) -
    sixEnvelopeSlope (b*x + d*y) * (b*x + d*y))) hsum
  linarith only [mul_le_mul_of_nonneg_left (sixEnvelope_support (b*x + d*y) x) hb,
    mul_le_mul_of_nonneg_left (sixEnvelope_support (b*x + d*y) y) hd, h]

def sixT₁ : ℝ := 4*Real.log (1+0.535)

theorem sixT₁_bounds : sixA < sixT₁ ∧ sixT₁ < 4*Real.log 2 := by
  refine ⟨sixA_lt_line, ?_⟩
  unfold sixT₁
  exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num)

private theorem sixB2_eq_line (t : ℝ) : sixB2 t = sixLine 0.535 t := by
  rw [sixB2, sixLine, returnDual, ite_eq_left (by norm_num), sub_zero]

theorem sixB2_le (t : ℝ) : sixB2 t ≤ sixEnvelope t := by
  rw [sixB2_eq_line]
  exact sixLine_le_envelope (by norm_num) _

theorem sixEnvelope_first (ht : t ∈ Icc (0:ℝ) (4*Real.log 2)) :
    sixEnvelope t = 4*(Real.exp (t/4)-1)-t := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    simp [sixEnvelope]
  · rw [sixEnvelope, ite_eq_right (not_le.mpr h), ite_eq_left ht.2]

theorem sixB0_le (ht : t ∈ Icc (0:ℝ) 1) : sixB0 t ≤ sixEnvelope t := by
  have ht' : t ≤ 4*Real.log 2 :=
    ht.2.trans (le_trans sixA_bounds.1.le (sixT₁_bounds.1.le.trans sixT₁_bounds.2.le))
  rw [sixEnvelope_first ⟨ht.1, ht'⟩, sixB0]
  have ht0 := ht.1
  linarith only [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ t/4),
    mul_le_mul_of_nonneg_right ht.2 (sq_nonneg t), pow_nonneg ht0 4, sq_nonneg t]

/-- The gap B₁ − 𝓑 is convex on the quadratic branch. -/
private theorem sixGap_convex :
    ConvexOn ℝ (Icc 1 sixA) (fun t => sixB1 t - (4*(Real.exp (t/4)-1)-t)) := by
  have d (t : ℝ) : HasDerivAt (fun t => sixB1 t - (4*(Real.exp (t/4)-1)-t))
      (0.29 + sixK₁*(t-1) - (Real.exp (t/4)-1)) t := by
    convert (sixB1_deriv t).sub
      (((((hasDerivAt_id' t).div_const 4).exp.sub_const 1).const_mul 4).sub
        (hasDerivAt_id' t)) using 1
    ring
  have d' (t : ℝ) : HasDerivAt (fun t => 0.29 + sixK₁*(t-1) - (Real.exp (t/4)-1))
      (sixK₁-Real.exp (t/4)/4) t := by
    convert ((((hasDerivAt_id' t).sub_const 1).const_mul sixK₁).const_add 0.29).sub
      (((hasDerivAt_id' t).div_const 4).exp.sub_const 1) using 1
    ring
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).hasDerivWithinAt)
    (fun x _ => (d' x).hasDerivWithinAt)
  intro x hx
  have hx' : x ≤ 4*Real.log 2 := (interior_subset hx).2.trans
    (sixT₁_bounds.1.le.trans sixT₁_bounds.2.le)
  have h := (Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp
    (show x/4 ≤ Real.log 2 by linarith)
  linarith only [sixK_bounds.1, h]

theorem sixB1_le (ht : t ∈ Icc 1 sixA) : sixB1 t ≤ sixEnvelope t := by
  have hs : ∀ x ∈ Icc 1 sixA, x ∈ Icc (0:ℝ) (4*Real.log 2) := fun _ hx =>
    ⟨zero_le_one.trans hx.1, hx.2.trans (sixT₁_bounds.1.le.trans sixT₁_bounds.2.le)⟩
  have h₁ := left_mem_Icc.mpr sixA_bounds.1.le
  have h₂ := right_mem_Icc.mpr sixA_bounds.1.le
  have h := sixGap_convex.le_max_of_mem_Icc h₁ h₂ ht
  simp only [← sixEnvelope_first (hs _ h₁), ← sixEnvelope_first (hs _ h₂),
    ← sixEnvelope_first (hs _ ht), ← sixB_initial_join, sixB_join] at h
  exact sub_nonpos.mp (h.trans (max_le (sub_nonpos.mpr (sixB0_le (by norm_num)))
    (sub_nonpos.mpr (sixB2_le _))))

theorem sixEnvelopeSlope_join : sixEnvelopeSlope sixT₁ = 0.535 := by
  rw [sixEnvelopeSlope_first ⟨(zero_lt_one.trans sixA_bounds.1).le.trans sixT₁_bounds.1.le,
    sixT₁_bounds.2.le⟩, sixT₁, mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0),
    Real.exp_log (by norm_num : (0:ℝ) < 1+0.535)]
  norm_num

theorem sixB2_join : sixB2 sixT₁ = sixEnvelope sixT₁ := by
  rw [sixB2_eq_line, sixEnvelope_eq_line, sixEnvelopeSlope_join]

/-- The actual negative price of six-normal (2), zero outside the positive half-line. -/
def sixNegative (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then sixB0 t else if t ≤ sixA then sixB1 t
  else if t ≤ sixT₁ then sixB2 t else sixEnvelope t

theorem sixNegative_of_nonpos (ht : t ≤ 0) : sixNegative t = 0 := ite_eq_left ht

theorem sixNegative_le (t : ℝ) : sixNegative t ≤ sixEnvelope t := by
  unfold sixNegative
  split
  · rename_i h
    rw [sixEnvelope, ite_eq_left h]
  rename_i ht
  split
  · exact sixB0_le ⟨(not_le.mp ht).le, by assumption⟩
  rename_i hu
  split
  · exact sixB1_le ⟨(not_le.mp hu).le, by assumption⟩
  split
  · exact sixB2_le _
  · exact le_rfl

theorem sixNegative_dual (t : ℝ) :
    ∃ a ∈ Icc (0:ℝ) 1.04715,
      sixNegative t ≤ a*t - 4*((1+a)*Real.log (1+a)-a) - returnDual a :=
  ⟨_, sixEnvelopeSlope_mem t, (sixNegative_le t).trans_eq (sixEnvelope_eq_line t)⟩

theorem sixNegative_convex : ConvexOn ℝ univ sixNegative := by
  have hlin : ConvexOn ℝ (Icc sixA sixT₁) sixB2 := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x _ y _ u v _ _ h
    simp only [smul_eq_mul, sixB2]
    linarith only [congrArg (fun z => z * (4*((1+0.535)*Real.log (1+0.535)-0.535))) h]
  have he := sixEnvelope_deriv sixT₁
  rw [sixEnvelopeSlope_join] at he
  have hc₂ := convex_glue_Ici sixT₁_bounds.1 hlin
    (sixEnvelope_convex.subset (subset_univ _) (convex_Ici _)) sixB2_join
    (sixB2_deriv sixT₁) he
  have hd₁ := sixB1_deriv sixA
  rw [sixSlope_join] at hd₁
  have hc₁ := convex_glue_Ici sixA_bounds.1
    (sixB1_convex.subset (subset_univ _) (convex_Icc _ _)) hc₂
    (by rw [ite_eq_left sixT₁_bounds.1.le, sixB_join]) hd₁
    ((sixB2_deriv sixA).congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds sixT₁_bounds.1] with x hx using ite_eq_left (le_of_lt hx)))
  have hd₀ := sixB0_deriv 1
  have hd := sixB1_deriv 1
  norm_num at hd₀ hd
  have hc₀ := convex_glue_Ici zero_lt_one sixB0_convex hc₁
    (by rw [ite_eq_left sixA_bounds.1.le, sixB_initial_join]) hd₀
    (hd.congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds sixA_bounds.1] with x hx using ite_eq_left (le_of_lt hx)))
  have hzero := sixB0_deriv 0
  norm_num at hzero
  exact convex_glue_right (convexOn_const (0:ℝ) (convex_Iic _)) hc₀
    (by norm_num [sixB0]) (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt
    (hzero.congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with x hx using
        ite_eq_left (le_of_lt hx))).hasDerivWithinAt

def sixNegativeSlope (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 0.35*t^2-0.06*t^3
  else if t ≤ sixA then 0.29+sixK₁*(t-1)
  else if t ≤ sixT₁ then 0.535 else sixEnvelopeSlope t

theorem sixNegative_deriv (t : ℝ) : HasDerivAt sixNegative (sixNegativeSlope t) t := by
  have h₂ := hasDerivAt_glue_le (f' := fun _ => 0.535) sixB2_join
    sixEnvelopeSlope_join.symm sixB2_deriv sixEnvelope_deriv
  have h₁ := hasDerivAt_glue_le (k := sixA) (f := sixB1)
    (f' := fun x => 0.29+sixK₁*(x-1))
    (by rw [ite_eq_left sixT₁_bounds.1.le, sixB_join])
    (by rw [ite_eq_left sixT₁_bounds.1.le, sixSlope_join]) sixB1_deriv h₂
  have h₀ := hasDerivAt_glue_le (k := 1) (f := sixB0)
    (f' := fun x => 0.35*x^2-0.06*x^3)
    (by rw [ite_eq_left sixA_bounds.1.le, sixB_initial_join])
    (by rw [ite_eq_left sixA_bounds.1.le]; norm_num) sixB0_deriv h₁
  exact hasDerivAt_glue_le (k := 0) (f := fun _ => 0) (f' := fun _ => 0)
    (by norm_num [sixB0]) (by norm_num) (fun x => hasDerivAt_const x (0:ℝ)) h₀ t

theorem sixNegativeSlope_mem (t : ℝ) : sixNegativeSlope t ∈ Icc (0:ℝ) 1.04715 := by
  unfold sixNegativeSlope
  split
  · norm_num
  rename_i ht
  split
  · rename_i h
    have ht0 := (not_le.mp ht).le
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg t), sq_nonneg t]
    · nlinarith only [pow_nonneg ht0 3, mul_le_mul_of_nonneg_right h ht0, h]
  rename_i h
  split
  · rename_i ha
    constructor
    · linarith only [mul_nonneg sixK_pos.le (sub_nonneg.mpr (not_le.mp h).le)]
    · linarith only [sixSlope_join, mul_le_mul_of_nonneg_left ha sixK_pos.le]
  split
  · norm_num
  · exact sixEnvelopeSlope_mem _

theorem sixNegative_mono : Monotone sixNegative := by
  apply monotone_of_deriv_nonneg
  · exact fun x => (sixNegative_deriv x).differentiableAt
  · intro x
    rw [(sixNegative_deriv x).deriv]
    exact (sixNegativeSlope_mem x).1

theorem sixNegative_nonneg (t : ℝ) : 0 ≤ sixNegative t := by
  rcases le_total t 0 with h | h
  · exact (sixNegative_of_nonpos h).ge
  · exact (sixNegative_of_nonpos le_rfl).ge.trans (sixNegative_mono h)

/-- No conditional price, slope bound or dual hypothesis remains. -/
theorem six_concrete_balanced {V : Type*} [Fintype V] [DecidableEq V]
    (k : V) (L : V → ℝ) (hk : L k = 1) (hL : ∀ i, L i ∈ Ioc (0:ℝ) 1)
    (hn : Fintype.card V ≤ 6) (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbal : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    0 ≤ ∑ i, ∑ j, w i j * cyclePrice k L 2.0472 sixNegative i j :=
  six_balanced_price (sixNegative_convex.subset (subset_univ _) (convex_Ici _))
    (fun _ ht => sixNegative_of_nonpos ht) (fun t _ => sixNegative_dual t)
    k L hk hL hn w hw hbal

end JointEntropy

