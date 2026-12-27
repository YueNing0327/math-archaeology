import JointEntropy.HexEvalDefs

/-! six-small.md §6.2: supporting lines at an arbitrary anchor x ≥ 2.
Beyond 12 it suffices to keep the limiting affine bounds on K and W;
the resulting coefficient of k is nonpositive for every label. -/
noncomputable section
open Real Set
namespace JointEntropy.Hex.Eval
variable {x k g D : ℝ}

private theorem upper {f v a : ℝ → ℝ}
    (hd : ∀ t, 2 ≤ t → HasDerivAt f (v t) t)
    (hd' : ∀ t, 2 ≤ t → HasDerivAt v (a t) t)
    (ha : ∀ t, 2 ≤ t → a t ≤ 0) (hx : 2 ≤ x) (hk : 2 ≤ k) :
    f k ≤ f x + v x*(k-x) := by
  have hc : ConcaveOn ℝ (Ici 2) f :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := v) (f'' := a) (convex_Ici _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => (hd' t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => ha t (interior_subset ht))
  rcases lt_trichotomy x k with h|h|h
  · have hs := hc.slope_le_of_hasDerivAt hx hk h (hd x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · simp [h]
  · have hs := hc.le_slope_of_hasDerivAt hk hx h (hd x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]

private def kSlope (t : ℝ) := exp (-2*log 2/t)*(1+2*log 2/t)
private def kSecond (t : ℝ) := exp (-2*log 2/t)*(2*log 2)^2/t^3

private theorem kDeriv (t : ℝ) (ht : 2 ≤ t) : HasDerivAt sixK (kSlope t) t := by
  have ht' : 0 < t := by linarith only [ht]
  have h := hasDerivAt_id' t
  have he := ((hasDerivAt_const t (-2*log 2)).div h ht'.ne').exp
  convert h.mul he using 1
  · rfl
  simp only [Pi.div_apply, kSlope]
  field_simp
  ring

private theorem kDeriv' (t : ℝ) (ht : 2 ≤ t) : HasDerivAt kSlope (kSecond t) t := by
  have ht' : 0 < t := by linarith only [ht]
  have h := hasDerivAt_id' t
  have he := ((hasDerivAt_const t (-2*log 2)).div h ht'.ne').exp
  have hc := ((hasDerivAt_const t (2*log 2)).div h ht'.ne').const_add 1
  convert he.mul hc using 1
  · rfl
  simp only [Pi.div_apply, kSecond]
  field_simp
  ring

theorem ktangent (hx : 2 ≤ x) (hk : 2 ≤ k) : stretch x k ≤ sixK k := by
  have he := upper (f := -sixK) (v := -kSlope) (a := -kSecond)
    (fun t ht => (kDeriv t ht).neg) (fun t ht => (kDeriv' t ht).neg)
    (fun t ht => neg_nonpos.mpr (show 0 ≤ kSecond t by
      have ht' : 0 < t := by linarith only [ht]
      unfold kSecond
      positivity)) hx hk
  simp only [Pi.neg_apply, kSlope] at he
  unfold sixK at he
  unfold stretch sixK
  linarith only [he]

private def wSlope (t : ℝ) := log (1-1/t)+1/t+2*log 2/t^2
private def wSecond (t : ℝ) := (t/(t-1)-4*log 2)/t^3

private theorem wDeriv (t : ℝ) (ht : 2 ≤ t) : HasDerivAt sixW (wSlope t) t := by
  have ht' : 0 < t := by linarith only [ht]
  have h₁ : 0 < t-1 := by linarith only [ht]
  have h₂ : 0 < 1-1/t := sub_pos.mpr ((div_lt_one ht').mpr (by linarith only [ht]))
  have h := hasDerivAt_id' t
  have hl := (((hasDerivAt_const t (1:ℝ)).div h ht'.ne').const_sub 1).log h₂.ne'
  have hc := (hasDerivAt_const t (2*log 2)).div h ht'.ne'
  convert (h.sub_const 1).mul (hl.add hc) using 1
  · rfl
  simp only [Pi.add_apply, Pi.div_apply, wSlope]
  rw [show 1-1/t = (t-1)/t by field_simp]
  field_simp
  ring

private theorem wDeriv' (t : ℝ) (ht : 2 ≤ t) : HasDerivAt wSlope (wSecond t) t := by
  have ht' : 0 < t := by linarith only [ht]
  have h₁ : 0 < t-1 := by linarith only [ht]
  have h₂ : 0 < 1-1/t := sub_pos.mpr ((div_lt_one ht').mpr (by linarith only [ht]))
  have h := hasDerivAt_id' t
  have hi := (hasDerivAt_const t (1:ℝ)).div h ht'.ne'
  have hl := (hi.const_sub 1).log h₂.ne'
  have hc := (hasDerivAt_const t (2*log 2)).div (h.pow 2) (by simpa using pow_ne_zero 2 ht'.ne')
  convert (hl.add hi).add hc using 1
  · rfl
  simp only [Pi.div_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, wSecond]
  rw [show 1-1/t = (t-1)/t by field_simp]
  field_simp
  ring

theorem wtangent (hx : 2 ≤ x) (hk : 2 ≤ k) : sixW k ≤ shear x k := by
  have ha (t : ℝ) (ht : 2 ≤ t) : wSecond t ≤ 0 := by
    have h₁ : 0 < t-1 := by linarith only [ht]
    have h₂ : t/(t-1) ≤ 2 := (div_le_iff₀ h₁).mpr (by linarith only [ht])
    have ht' : 0 < t := by linarith only [ht]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [h₂, log_two_gt_d9]) (by positivity)
  have hx' : 0 < x := by linarith only [hx]
  refine (upper wDeriv wDeriv' ha hx hk).trans_eq ?_
  unfold sixW wSlope shear
  dsimp only
  field_simp
  ring

theorem ktail (hk : 2 ≤ k) : k-2*log 2 ≤ sixK k := by
  have hk' : 0 < k := by linarith only [hk]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (-2*log 2/k)) hk'.le)
  exact le_of_eq (by field_simp; ring)

theorem wtail (hk : 2 ≤ k) : sixW k ≤ 2*log 2-1 := by
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < 1-1/k := sub_pos.mpr ((div_lt_one hk₀).mpr (by linarith))
  have h := log_le_sub_one_of_pos hk₁
  unfold sixW
  calc
    _ ≤ (k-1) * ((1-1/k-1) + 2*log 2/k) :=
      mul_le_mul_of_nonneg_left (add_le_add_left h _) (by linarith)
    _ = (2*log 2-1) * ((k-1)/k) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by linarith only [log_two_gt_d9])
      ((div_le_one hk₀).mpr (by linarith))


/-- The affine tail coefficient is nonpositive by the exponential bound
for the positive price. No optimization in the label is needed. -/
theorem raw_tail (s : Scene) (hg : 0 ≤ g) (hD : 0 ≤ D) (hk : 12 ≤ k) (n m S : ℝ) :
    trueRaw s g D S k n m ≤
      raw s g ((1+g)*D) S 12 (12-2*log 2) (2*log 2-1) n m := by
  have hk' : 2 ≤ k := by linarith only [hk]
  have hc : 0 ≤ (1+g)*D*s.b := mul_nonneg (mul_nonneg (by positivity) hD) s.hb.1.le
  have hF : 1 ≤ F := by norm_num [F]
  have hw := mul_le_mul_of_nonneg_left (wtail hk') (zero_le_one.trans hF)
  have hK := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ktail hk') (add_nonneg hg hc)) (exp_pos s.ξ).le
  have hs : g*(1+s.ξ+positivePrice F s.ξ) ≤ (g+(1+g)*D*s.b)*exp s.ξ := by
    refine (mul_le_mul_of_nonneg_left
      (show 1+s.ξ+positivePrice F s.ξ ≤ exp s.ξ by
        linarith only [positivePrice_le_exp hF s.ξ]) hg).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (exp_pos s.ξ).le
  unfold trueRaw raw
  linarith only [hw, hK, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hk)]

end JointEntropy.Hex.Eval
end
