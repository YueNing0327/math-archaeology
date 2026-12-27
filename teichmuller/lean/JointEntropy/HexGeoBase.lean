import JointEntropy.HexGeoDefs
import JointEntropy.HexSlope
import JointEntropy.MidPrice

/-! The scalar curvature estimates used by the geometric enclosure.
All slope bounds are global, so a chord may cross a price switch. -/
open Set
namespace JointEntropy.Hex.Eval

theorem chord_of_convex {c l r : ℝ} {f : ℝ → ℝ}
    (h : ConvexOn ℝ (Icc l r) (fun x => f x + c*x^2/2)) (hc : 0 ≤ c) :
    Chord c l r f := by
  intro x hx
  have hlr := hx.1.trans hx.2
  have ha : ConvexOn ℝ (Icc l r) (fun y => -(c*(l+r)/2)*y) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro y _ z _ u v _ _ _
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  have he := (h.add ha).le_max_of_mem_Icc (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr) hx
  simp only [Pi.add_apply] at he
  have hu : f x + c*x^2/2 + -(c*(l+r)/2)*x ≤ max (f l) (f r) - c*l*r/2 :=
    he.trans (max_le (by linarith only [le_max_left (f l) (f r)])
      (by linarith only [le_max_right (f l) (f r)]))
  linarith only [hu, mul_nonneg hc (sq_nonneg (2*x-l-r))]

private theorem semiconcave {f d : ℝ → ℝ} {c : ℝ}
    (hd : ∀ x, HasDerivAt f (d x) x)
    (hg : ∀ ⦃x y⦄, x ≤ y → d y - d x ≤ c*(y-x)) :
    ConcaveOn ℝ univ (fun x => f x - c*x^2/2) := by
  have hq (x : ℝ) : HasDerivAt (fun t => c*t^2/2) (c*x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul c).div_const 2 using 1
    ring
  have he (x : ℝ) := (hd x).fun_sub (hq x)
  apply Antitone.concaveOn_univ_of_deriv (fun x => (he x).differentiableAt)
  intro x y hxy
  rw [(he x).deriv, (he y).deriv]
  linarith only [hg hxy]

theorem pos_semiconcave : ConcaveOn ℝ univ (fun x => positivePrice F x - F*x^2/2) :=
  semiconcave (positivePrice_hasDerivAt (by norm_num [F]))
    (fun _ _ h => positiveSlope_growth (by norm_num [F]) h)

theorem neg_semiconcave : ConcaveOn ℝ univ (fun x => sixNegative x - 0.52*x^2/2) :=
  semiconcave sixNegative_deriv (fun _ _ h => slope_upper h)

theorem P_semiconcave : ConcaveOn ℝ univ (fun x => sixP sixNegative x - F*x^2/2) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := pos_semiconcave.2 hx hy ha hb hab
  have h₂ := sixNegative_convex.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
  simp only [smul_eq_mul] at h₁ h₂ ⊢
  rw [show a*(-x)+b*(-y) = -(a*x+b*y) by ring] at h₂
  change a*(positivePrice F x-sixNegative (-x)-F*x^2/2) +
    b*(positivePrice F y-sixNegative (-y)-F*y^2/2) ≤
    positivePrice F (a*x+b*y)-sixNegative (-(a*x+b*y))-F*(a*x+b*y)^2/2
  linarith only [h₁,h₂]

theorem J_semiconcave {m : ℝ} (hm : m ∈ Icc (0:ℝ) M) :
    ConcaveOn ℝ univ (fun x => J m x - F*x^2/2) := by
  have hF : 1 ≤ F := by norm_num [F]
  have hM : 0 < M := by norm_num [M]
  have he (x : ℝ) : HasDerivAt (J m) (m+(1-m/M)*positiveSlope F x) x := by
    simpa only [mul_one] using! ((hasDerivAt_id' x).const_mul m).fun_add
      ((positivePrice_hasDerivAt hF x).const_mul (1-m/M))
  refine semiconcave he ?_
  intro x y hxy
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (positiveSlope_mono F hxy))
    (sub_le_self _ (div_nonneg hm.1 hM.le))).trans (positiveSlope_growth hF hxy)

end JointEntropy.Hex.Eval
