import JointEntropy.TenCompDefs
noncomputable section
open MeasureTheory Set
namespace JointEntropy.Ten.Comp
variable {l : ℝ} {f : ℝ → ℝ}

/-- Uniform secant bounds give global Lipschitz continuity, including at
the switches of the negative price. -/
theorem Profile.continuous (hf : Profile l f) : Continuous f := by
  let C : NNReal := ⟨1.431*l, mul_nonneg (by norm_num) hf.nonneg⟩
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

theorem Profile.right_bounds (hf : Profile l f) (x : ℝ) :
    derivWithin f (Ioi x) x ∈ Icc l (1.431*l) := by
  have h₁ : Monotone (fun y => f y - l*y) := by
    intro a b hab
    linarith only [hf.lower hab]
  have h₂ : Monotone (fun y => 1.431*l*y - f y) := by
    intro a b hab
    linarith only [hf.upper hab]
  have h₃ := (h₁.monotoneOn (Ioi x)).derivWithin_nonneg (x := x)
  have h₄ := (h₂.monotoneOn (Ioi x)).derivWithin_nonneg (x := x)
  rw [((hf.right x).fun_sub ((hasDerivAt_id' x).const_mul l).hasDerivWithinAt).derivWithin
    (uniqueDiffWithinAt_Ioi x)] at h₃
  rw [(((hasDerivAt_id' x).const_mul (1.431*l)).hasDerivWithinAt.fun_sub
    (hf.right x)).derivWithin (uniqueDiffWithinAt_Ioi x)] at h₄
  exact ⟨by linarith only [h₃], by linarith only [h₄]⟩

/-- The decay estimate is linear in the pair (mass, excess slope).
In particular it remains valid for arbitrary sums of label classes. -/
theorem Profile.add (hf : Profile l f) {k : ℝ} {g : ℝ → ℝ} (hg : Profile k g) :
    Profile (l+k) (fun x => f x+g x) := by
  have hd (x : ℝ) := (hf.right x).fun_add (hg.right x)
  have he (x : ℝ) := (hd x).derivWithin (uniqueDiffWithinAt_Ioi x)
  refine ⟨add_nonneg hf.nonneg hg.nonneg, ?_, ?_, ?_, ?_⟩
  · intro x y h
    linarith only [hf.lower h, hg.lower h]
  · intro x y h
    linarith only [hf.upper h, hg.upper h]
  · intro x
    rw [he]
    exact hd x
  · intro x y h
    rw [he, he]
    convert add_le_add (hf.compare h) (hg.compare h) using 1
    · unfold decay; ring
    · ring

theorem Profile.smul (hf : Profile l f) {k : ℝ} (hk : 0 ≤ k) :
    Profile (k*l) (fun x => k*f x) := by
  have hd (x : ℝ) := (hf.right x).const_mul k
  have he (x : ℝ) := (hd x).derivWithin (uniqueDiffWithinAt_Ioi x)
  refine ⟨mul_nonneg hk hf.nonneg, ?_, ?_, ?_, ?_⟩
  · intro x y h
    linarith only [mul_le_mul_of_nonneg_left (hf.lower h) hk]
  · intro x y h
    linarith only [mul_le_mul_of_nonneg_left (hf.upper h) hk]
  · intro x
    rw [he]
    exact hd x
  · intro x y h
    rw [he, he]
    convert mul_le_mul_of_nonneg_left (hf.compare h) hk using 1
    · unfold decay; ring
    · ring

end JointEntropy.Ten.Comp
