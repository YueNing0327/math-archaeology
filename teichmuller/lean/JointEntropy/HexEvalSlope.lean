import JointEntropy.HexEvalDefs

/-! six-small-positive.md (1) and six-small.md §6.2. The improving
coefficient of A(T) uses the actual maximizing slope. The slope grid
is applied to the original expression, not to a substituted maximum. -/
noncomputable section
open Real Set
namespace JointEntropy.Hex.Eval

private theorem M_pos : 0 < M := by norm_num [M]
private theorem F_ge : 1 ≤ F := by norm_num [F]
private theorem F_sub : F-1 = M := by norm_num [F,M]

private theorem slope_mem (t : ℝ) : positiveSlope F t ∈ Icc 0 M := by
  rw [← F_sub]
  exact positiveSlope_mem F_ge t

private theorem slope_exp {t : ℝ} (ht : 0 ≤ t) : 1+positiveSlope F t ≤ exp t := by
  rw [positiveSlope, max_eq_left (sub_nonneg.mpr (one_le_exp_iff.mpr ht))]
  linarith only [min_le_right (F-1) (exp t-1)]

private theorem slope_jump {w t : ℝ} (hw : 0 ≤ w) (ht : 0 ≤ t) :
    positiveSlope F w + (1-positiveSlope F w/M)*positiveSlope F t ≤ positiveSlope F (w+t) := by
  obtain ⟨hm,hm'⟩ := slope_mem w
  obtain ⟨hr,hr'⟩ := slope_mem t
  have ha : 0 ≤ 1-positiveSlope F w/M := sub_nonneg.mpr ((div_le_one M_pos).mpr hm')
  refine le_min ?_ (le_max_of_le_left ?_)
  · rw [F_sub]
    have h := mul_le_mul_of_nonneg_left hr' ha
    rw [sub_mul _ _ M, div_mul_cancel₀ _ M_pos.ne'] at h
    linarith only [h]
  · have h := mul_le_mul (slope_exp hw) (slope_exp ht) (by positivity) (exp_pos _).le
    rw [exp_add]
    linarith only [h, mul_nonneg (div_nonneg hm M_pos.le) hr, mul_nonneg hm hr]

theorem pos_jump {w T : ℝ} (hw : 0 ≤ w) (hT : 0 ≤ T) :
    J (positiveSlope F w) T ≤ positivePrice F (w+T)-positivePrice F w := by
  rcases hT.eq_or_lt with h | h
  · simp [← h, J]
  let m := positiveSlope F w
  let f (t : ℝ) := positivePrice F (w+t)-J m t
  let d (t : ℝ) := positiveSlope F (w+t)-(m+(1-m/M)*positiveSlope F t)
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have h₁ := (positivePrice_hasDerivAt F_ge (w+t)).comp t
      ((hasDerivAt_id' t).const_add w)
    have h₂ := ((hasDerivAt_id' t).const_mul m).add
      ((positivePrice_hasDerivAt F_ge t).const_mul (1-m/M))
    convert h₁.sub h₂ using 1
    · rfl
    · unfold d
      ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f d h
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hd0 : 0 ≤ d t := sub_nonneg.mpr (slope_jump hw ht.1.le)
  rw [sub_zero, eq_div_iff h.ne'] at he
  have hzero : f 0 = positivePrice F w := by simp [f,J]
  rw [hzero] at he
  change d t * T = positivePrice F (w+T)-J (positiveSlope F w) T-positivePrice F w at he
  linarith only [he, mul_nonneg hd0 h.le]

/-- Subtracting the quadratic makes C concave on the entire nonnegative
axis, so the interpolation cost is at most half the product of the
two distances to the endpoints. -/
private theorem C_quadratic {m x : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) :
    C x ≤ C m + log (1+m)*(x-m) + (x-m)^2/2 := by
  let f (t : ℝ) := C t - t^2/2
  let d (t : ℝ) := log (1+t)-t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (d t) t := by
    have h1 : 0 < 1+t := by positivity
    have ht' := hasDerivAt_id' t
    have ha := ht'.const_add (1:ℝ)
    have hb := ((ha.mul (ha.log h1.ne')).sub ht').sub ((ht'.pow 2).div_const 2)
    convert hb using 1
    · rfl
    · unfold d
      field_simp
      ring
  have hmono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : d b ≤ d a := by
    have ha' : 0 < 1+a := by positivity
    have hb' : 0 < 1+b := by linarith only [ha,hab]
    have h := log_le_sub_one_of_pos (div_pos hb' ha')
    rw [log_div hb'.ne' ha'.ne', show (1+b)/(1+a)-1 = ((1+b)-(1+a))/(1+a) by
      rw [sub_div, div_self ha'.ne']] at h
    have hle : ((1+b)-(1+a))/(1+a) ≤ b-a := by
      rw [div_le_iff₀ ha']
      linarith only [mul_nonneg (sub_nonneg.mpr hab) ha]
    unfold d
    linarith only [h, hle]
  have hsec {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
      (b-a)*d b ≤ f b-f a ∧ f b-f a ≤ (b-a)*d a := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f d hab
      (fun x h => (hd x (ha.trans h.1)).continuousAt.continuousWithinAt)
      (fun x h => hd x (ha.trans h.1.le))
    rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he, mul_comm (d t)]
    exact ⟨mul_le_mul_of_nonneg_left (hmono (ha.trans ht.1.le) ht.2.le) (sub_nonneg.mpr hab.le),
      mul_le_mul_of_nonneg_left (hmono ha ht.1.le) (sub_nonneg.mpr hab.le)⟩
  have hs : f x-f m ≤ (x-m)*d m := by
    rcases lt_trichotomy m x with h|h|h
    · exact (hsec hm h).2
    · subst x; simp
    · linarith only [(hsec hx h).1]
  unfold f d at hs
  linarith only [hs]

private theorem slope_chord {a b m L R : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hw : b-a ≤ 0.5472) (hm : m ∈ Icc a b)
    (hl : L+R*a-C a ≤ -0.038) (hr : L+R*b-C b ≤ -0.038) :
    L+R*m-C m ≤ 0 := by
  have hm0 := ha.trans hm.1
  have hleft := (sub_le_sub_left (C_quadratic hm0 ha) (L+R*a)).trans hl
  have hright := (sub_le_sub_left (C_quadratic hm0 (ha.trans hab.le)) (L+R*b)).trans hr
  have hcost : (b-m)*(m-a)/2 ≤ 0.038 := by
    linarith only [sq_nonneg (b+a-2*m),
      mul_self_le_mul_self (sub_nonneg.mpr hab.le) hw]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  linarith only [mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hm.2),
    mul_le_mul_of_nonneg_left hright (sub_nonneg.mpr hm.1),
    mul_le_mul_of_nonneg_left hcost (sub_nonneg.mpr hab.le)]

/-- The nonpositive label has only the zero slope. For the positive
label interpolate on [0,1/2] and [1/2,M], charging the tax once. -/
theorem slope_reduce (s : Scene) (g D S k n : ℝ)
    (h : ∀ m, GoodSlope s.positive m → trueRaw s g D S k n m ≤ -tax s.positive)
    (m : ℝ) (hm : if s.positive then m ∈ Icc 0 M else m = 0) :
    trueRaw s g D S k n m ≤ 0 := by
  by_cases hs : s.positive = true
  · simp only [GoodSlope, tax, hs, ite_true] at hm h
    let T := shift s.y s.u
    let L := trueRaw s g D S k n 0 + C 0
    let R := -s.t-n*(T-positivePrice F T/M)
    have he (x : ℝ) : trueRaw s g D S k n x = L+R*x-C x := by
      simp only [L, R, T, trueRaw, raw, charge, hs, ite_true, J]
      ring
    rw [he]
    simp_rw [he] at h
    have hh := h (1/2) (Or.inr (Or.inl rfl))
    rcases le_total m (1/2) with hleft|hright
    · exact slope_chord le_rfl (by norm_num) (by norm_num) ⟨hm.1,hleft⟩
        (h 0 (Or.inl rfl)) hh
    · exact slope_chord (by norm_num) (by norm_num [M]) (by norm_num [M]) ⟨hright,hm.2⟩
        hh (h M (Or.inr (Or.inr rfl)))
  · simp only [GoodSlope, tax, ite_eq_right hs, neg_zero] at hm h
    exact h m hm

end JointEntropy.Hex.Eval
