import JointEntropy.HexGeoBase

/-! Coordinate interpolation for a *single* affine face of the geometric
price. The correction F is transported through the affine shift before
assembling either sign of the label. -/

open Real Set
namespace JointEntropy.Hex.Eval

variable {positive : Bool} {n R m a k u y l r t θ x z : ℝ}

private theorem semi_gap {f : ℝ → ℝ} {c : ℝ}
    (hf : ConcaveOn ℝ univ (fun s => f s-c*s^2/2)) (h₀ : 0 ≤ 1-θ) (h₁ : 0 ≤ θ)
    (x z : ℝ) :
    (1-θ)*f x + θ*f z ≤ f ((1-θ)*x+θ*z) + c*(1-θ)*θ*(x-z)^2/2 := by
  have h := hf.2 (mem_univ x) (mem_univ z) h₀ h₁ (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at h
  linarith only [h]

private theorem shift_gap {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ univ (fun s => f s-F*s^2/2)) (hy : 0 ≤ y)
    (h₀ : 0 ≤ 1-θ) (h₁ : 0 ≤ θ) (x z t : ℝ) :
    (1-θ)*f (shift y x-t) + θ*f (shift y z-t) ≤
      f (shift y ((1-θ)*x+θ*z)-t) + F*(1-θ)*θ*(x-z)^2/2 := by
  have h := semi_gap hf h₀ h₁ (shift y x-t) (shift y z-t)
  rw [show (1-θ)*(shift y x-t)+θ*(shift y z-t) = shift y ((1-θ)*x+θ*z)-t by
    unfold shift; ring] at h
  refine h.trans (add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by unfold F; positivity)) (by norm_num)) _)
  rw [show shift y x-t-(shift y z-t) = (1-exp (-y))*(x-z) by unfold shift; ring, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hy)))
    (sub_le_self _ (exp_pos _).le))

private theorem facet_blend (hf : Face a k) (hy : 0 ≤ y)
    (h₀ : 0 ≤ 1-θ) (h₁ : 0 ≤ θ) (x z : ℝ) :
    facet a k ((1-θ)*x+θ*z) y ≤ (1-θ)*facet a k x y+θ*facet a k z y := by
  have hk : 0 ≤ k := by rcases hf with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have he := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hy))
  rw [← sub_nonneg, show (1-θ)*facet a k x y + θ*facet a k z y -
      facet a k ((1-θ)*x+θ*z) y =
      exp (-y)^2*k*(1-exp (-y))*(1-θ)*θ*(x-z)^2 by unfold facet shift; ring]
  positivity

private theorem log_blend (hR : 0 ≤ R) (hl : R=0 ∨ 0 < l)
    (hx : x ∈ Icc l r) (hz : z ∈ Icc l r) (h₀ : 0 ≤ 1-θ) (h₁ : 0 ≤ θ) :
    R*((1-θ)*log x+θ*log z) ≤ R*log ((1-θ)*x+θ*z) := by
  rcases hl with h|h
  · simp [h]
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr (h.trans_le hx.1)) (mem_Ioi.mpr (h.trans_le hz.1))
    h₀ h₁ (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at hh
  exact mul_le_mul_of_nonneg_left hh hR

theorem chord_u (hf : Face a k) (hn : 0 ≤ n) (hm : m ∈ Icc 0 M)
    (hy : 0 ≤ y) (hR : 0 ≤ R) (hl : R=0 ∨ 0 < l) :
    Chord (n*F) l r (fun u => patch positive a k n R m u y t) := by
  refine chord_of_convex ⟨convex_Icc _ _, ?_⟩ (by unfold F; positivity)
  intro x hx z hz w θ hw hθ hwθ
  rw [show w = 1-θ by linarith only [hwθ]] at hw ⊢
  have hlog := log_blend hR hl hx hz hw hθ
  have hfac := mul_le_mul_of_nonneg_left (facet_blend hf hy hw hθ x z) hn
  cases positive
  · simp only [smul_eq_mul, patch, Bool.false_eq_true, ite_false]
    have h := shift_gap P_semiconcave hy hw hθ x z t
    linarith only [hlog, hfac, mul_le_mul_of_nonneg_left h hn]
  simp only [smul_eq_mul, patch, ite_true]
  have h := shift_gap (J_semiconcave hm) hy hw hθ x z 0
  simp only [sub_zero] at h
  linarith only [hlog, hfac, mul_le_mul_of_nonneg_left h hn]

theorem chord_t (hn : 0 ≤ n) :
    Chord (bendT positive n) l r (fun t => patch positive a k n R m u y t) := by
  cases positive
  · refine chord_of_convex ⟨convex_Icc _ _, ?_⟩ (by simp [bendT]; unfold F; positivity)
    intro x _ z _ w θ hw hθ hwθ
    rw [show w = 1-θ by linarith only [hwθ]] at hw ⊢
    have hB := semi_gap neg_semiconcave hw hθ x z
    have hP := semi_gap P_semiconcave hw hθ (shift y u-x) (shift y u-z)
    rw [show (1-θ)*(shift y u-x)+θ*(shift y u-z) = shift y u-((1-θ)*x+θ*z) by ring,
      show (shift y u-x-(shift y u-z))^2 = (x-z)^2 by ring] at hP
    simp only [smul_eq_mul, bendT, patch, Bool.false_eq_true, ite_false]
    linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ 1+n by positivity),
      mul_le_mul_of_nonneg_left hP hn]
  intro x _
  simp [bendT,patch]

end JointEntropy.Hex.Eval
