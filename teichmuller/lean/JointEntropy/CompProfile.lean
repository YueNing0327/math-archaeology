import JointEntropy.CompDefs
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Comp
variable {l : ℝ} {f : ℝ → ℝ}

/-- Uniform secant bounds give global Lipschitz continuity, including at
the switches of the negative price. -/
theorem Profile.continuous (hf : Profile l f) : Continuous f := by
  let C : NNReal := ⟨1.377*l, mul_nonneg (by norm_num) hf.nonneg⟩
  have hd {x y : ℝ} (h : x ≤ y) : dist (f y) (f x) ≤ (C:ℝ)*dist y x := by
    have h₀ := (mul_nonneg hf.nonneg (sub_nonneg.mpr h)).trans (hf.lower h)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hf.upper h
  apply LipschitzWith.continuous (K := C)
  refine lipschitzWith_iff_dist_le_mul.mpr ?_
  intro x y
  rcases le_total y x with h|h
  · exact hd h
  · rw [dist_comm, dist_comm x y]
    exact hd h

private theorem profile_quad (l x : ℝ) :
    HasDerivAt (fun t : ℝ => 0.153/2*l*t^2) (0.153*l*x) x := by
  convert ((hasDerivAt_id' x).pow 2).const_mul (0.153/2*l) using 1
  ring

theorem Profile.right (hf : Profile l f) (x : ℝ) :
    HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x := by
  have hd := hf.convex.differentiableWithinAt_Ioi_of_mem_interior (x := x) (by simp)
  have h := hd.fun_sub (profile_quad l x).differentiableAt.differentiableWithinAt
  simp only [add_sub_cancel_right] at h
  exact h.hasDerivWithinAt

theorem Profile.right_bounds (hf : Profile l f) (x : ℝ) :
    derivWithin f (Ioi x) x ∈ Icc l (1.377*l) := by
  have h₁ : Monotone (fun y => f y - l*y) := by
    intro a b hab
    linarith only [hf.lower hab]
  have h₂ : Monotone (fun y => 1.377*l*y - f y) := by
    intro a b hab
    linarith only [hf.upper hab]
  have h₃ := (h₁.monotoneOn (Ioi x)).derivWithin_nonneg (x := x)
  have h₄ := (h₂.monotoneOn (Ioi x)).derivWithin_nonneg (x := x)
  rw [((hf.right x).fun_sub ((hasDerivAt_id' x).const_mul l).hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Ioi x)] at h₃
  rw [(((hasDerivAt_id' x).const_mul (1.377*l)).hasDerivWithinAt.fun_sub
    (hf.right x)).derivWithin (uniqueDiffWithinAt_Ioi x)] at h₄
  exact ⟨by linarith only [h₃], by linarith only [h₄]⟩

theorem Profile.right_le (hf : Profile l f) {x y : ℝ} (h : x ≤ y) :
    derivWithin f (Ioi x) x - 0.153*l*(y-x) ≤ derivWithin f (Ioi y) y := by
  have hd (u : ℝ) : derivWithin (fun t => f t + 0.153/2*l*t^2) (Ioi u) u =
      derivWithin f (Ioi u) u + 0.153*l*u :=
    ((hf.right u).fun_add (profile_quad l u).hasDerivWithinAt).derivWithin
      (uniqueDiffWithinAt_Ioi u)
  have hxy := hf.convex.monotoneOn_rightDeriv (by simp) (by simp) h
  dsimp only at hxy
  rw [hd, hd] at hxy
  linarith only [hxy]

theorem Profile.add (hf : Profile l f) {k : ℝ} {g : ℝ → ℝ} (hg : Profile k g) :
    Profile (l+k) (fun x => f x+g x) := by
  refine ⟨add_nonneg hf.nonneg hg.nonneg, ?_, ?_, ?_⟩
  · intro x y h
    linarith only [hf.lower h, hg.lower h]
  · intro x y h
    linarith only [hf.upper h, hg.upper h]
  · have he : (fun x => f x + g x + 0.153/2*(l+k)*x^2) =
        (fun x => f x + 0.153/2*l*x^2) + (fun x => g x + 0.153/2*k*x^2) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [he]
    exact hf.convex.add hg.convex

theorem Profile.smul (hf : Profile l f) {k : ℝ} (hk : 0 ≤ k) :
    Profile (k*l) (fun x => k*f x) := by
  refine ⟨mul_nonneg hk hf.nonneg, ?_, ?_, ?_⟩
  · intro x y h
    linarith only [mul_le_mul_of_nonneg_left (hf.lower h) hk]
  · intro x y h
    linarith only [mul_le_mul_of_nonneg_left (hf.upper h) hk]
  · have he : (fun x => k*f x + 0.153/2*(k*l)*x^2) =
        k • (fun x => f x + 0.153/2*l*x^2) := by
      funext x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [he]
    exact hf.convex.smul hk

variable {r : ℝ} {w : ℝ → ℝ} {A : Set ℝ}

theorem curve_integrable (hr : 9 ≤ r) (_hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) (t : ℝ) :
    IntegrableOn (fun y => midRowPrice r (t+w y)) A := by
  have ht : Integrable (fun y => t+w y) (volume.restrict A) :=
    (integrableOn_const hfa).integrable.add hw.integrable
  have hone : Integrable (fun _ => (1:ℝ)) (volume.restrict A) := integrableOn_const hfa
  refine (hone.add (ht.abs.const_mul 3)).mono'
    ((midRowPrice_continuous hr).comp_aestronglyMeasurable ht.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact abs_midRowPrice_le hr _

private theorem curve_slope (hr : 9 ≤ r) (hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) {x y : ℝ} (h : x ≤ y) :
    volume.real A * (y-x) ≤ curve r w A y - curve r w A x ∧
    curve r w A y - curve r w A x ≤ 1.377 * volume.real A * (y-x) := by
  have hi := fun t => (curve_integrable hr hA hfa hw t).integrable
  let d (z : ℝ) := midRowPrice r (y+w z) - midRowPrice r (x+w z)
  have hd : Integrable d (volume.restrict A) := (hi y).sub (hi x)
  have step (z : ℝ) : y-x ≤ d z ∧ d z ≤ 1.377*(y-x) := by
    have hxy : x+w z ≤ y+w z := by linarith only [h]
    constructor
    · unfold d midRowPrice
      linarith only [positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.377) hxy,
        midB_mono hr (neg_le_neg hxy)]
    · unfold d
      linarith only [midRowPrice_slope_le hr hxy]
  have H₁ : (∫ _ in A, y-x) ≤ ∫ z in A, d z :=
    integral_mono (integrableOn_const hfa) hd (fun z => (step z).1)
  have H₂ : (∫ z in A, d z) ≤ ∫ _ in A, 1.377*(y-x) :=
    integral_mono hd (integrableOn_const hfa) (fun z => (step z).2)
  rw [setIntegral_const, smul_eq_mul] at H₁ H₂
  rw [curve, curve, ← integral_sub (hi y) (hi x)]
  exact ⟨H₁, H₂.trans_eq (by ring)⟩

/-- The translation of a semiconvex function is semiconvex with exactly
the same constant: all offset-dependent quadratic terms cancel. -/
private theorem curve_pointwise (hr : 9 ≤ r) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) (x y z : ℝ) :
    midRowPrice r (a*x+b*y+z) + 0.153/2*(a*x+b*y)^2 ≤
      (a*midRowPrice r (x+z) + b*midRowPrice r (y+z)) + 0.153/2*(a*x^2+b*y^2) := by
  have hp := (positivePrice_convex (by norm_num : (1:ℝ) ≤ 1.377)).2
    (mem_univ (x+z)) (mem_univ (y+z)) ha hb hab
  have hn := (midB_semiconcave hr).2 (mem_univ (-(x+z))) (mem_univ (-(y+z))) ha hb hab
  simp only [smul_eq_mul] at hp hn
  have ht : a*(x+z) + b*(y+z) = a*x+b*y+z := by
    linarith only [congrArg (fun c => c*z) hab]
  rw [ht] at hp
  rw [show a * -(x+z) + b * -(y+z) = -(a*x+b*y+z) by linarith only [ht]] at hn
  unfold midRowPrice
  linarith only [hp, hn, hab, ht, congrArg (fun c => c*z^2) hab]

theorem curve_profile (hr : 9 ≤ r) (hA : MeasurableSet A) (hfa : volume A ≠ ⊤)
    (hw : IntegrableOn w A) : Profile (volume.real A) (curve r w A) := by
  refine ⟨measureReal_nonneg, fun h => (curve_slope hr hA hfa hw h).1,
    fun h => (curve_slope hr hA hfa hw h).2, convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hi := fun t => (curve_integrable hr hA hfa hw t).integrable
  have hc (c : ℝ) : Integrable (fun _ => c) (volume.restrict A) := integrableOn_const hfa
  have hxy : Integrable (fun z => a * midRowPrice r (x+w z) + b * midRowPrice r (y+w z))
      (volume.restrict A) := ((hi x).const_mul a).add ((hi y).const_mul b)
  have hh := integral_mono ((hi (a*x+b*y)).add (hc (0.153/2*(a*x+b*y)^2)))
    (hxy.add (hc (0.153/2*(a*x^2+b*y^2)))) (fun z => curve_pointwise hr ha hb hab x y (w z))
  simp only [Pi.add_apply] at hh
  rw [integral_add (hi _) (hc _), integral_add hxy (hc _),
    setIntegral_const, setIntegral_const, integral_add ((hi x).const_mul a)
    ((hi y).const_mul b), integral_const_mul, integral_const_mul, smul_eq_mul, smul_eq_mul] at hh
  unfold curve
  linarith only [hh]

end JointEntropy.Comp
