import JointEntropy.PairDefs

/-! Profiles for dimension eight and nine. The weighted comparison is
linear in the pair (length, excess derivative), even at zero length. -/

noncomputable section
open Set
namespace JointEntropy.Pairing

variable {P : Plan} {l : ℝ} {f : ℝ → ℝ}

theorem Profile.continuous (hf : Profile P l f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (hf.diff x).continuousAt

/-- The two secant bounds pass to the derivative without dividing by l. -/
theorem Profile.bounds (hf : Profile P l f) (x : ℝ) :
    deriv f x ∈ Icc l ((1+P.M)*l) := by
  have h₁ : Monotone (fun y => f y - l*y) := by
    intro a b hab
    linarith only [hf.lower hab]
  have h₂ : Monotone (fun y => (1+P.M)*l*y - f y) := by
    intro a b hab
    linarith only [hf.upper hab]
  have h₃ := h₁.deriv_nonneg (x := x)
  have h₄ := h₂.deriv_nonneg (x := x)
  rw [((hf.diff x).fun_sub ((hasDerivAt_id' x).const_mul l)).deriv] at h₃
  rw [(((hasDerivAt_id' x).const_mul ((1+P.M)*l)).fun_sub (hf.diff x)).deriv] at h₄
  exact ⟨by linarith only [h₃], by linarith only [h₄]⟩

theorem Profile.add (hf : Profile P l f) {k : ℝ} {g : ℝ → ℝ} (hg : Profile P k g) :
    Profile P (l+k) (fun x => f x+g x) := by
  have hd (x : ℝ) := (hf.diff x).fun_add (hg.diff x)
  have he (x : ℝ) := (hd x).deriv
  refine ⟨add_nonneg hf.nonneg hg.nonneg, ?_, ?_, ?_, ?_⟩
  · intro x y h
    linarith only [hf.lower h, hg.lower h]
  · intro x y h
    linarith only [hf.upper h, hg.upper h]
  · intro x
    rw [he]
    exact hd x
  · intro z x y a b h
    rw [he, he]
    convert add_le_add (hf.compare h) (hg.compare h) using 1 <;> ring

theorem Profile.smul (hf : Profile P l f) {k : ℝ} (hk : 0 ≤ k) :
    Profile P (k*l) (fun x => k*f x) := by
  have hd (x : ℝ) := (hf.diff x).const_mul k
  have he (x : ℝ) := (hd x).deriv
  refine ⟨mul_nonneg hk hf.nonneg, ?_, ?_, ?_, ?_⟩
  · intro x y h
    linarith only [mul_le_mul_of_nonneg_left (hf.lower h) hk]
  · intro x y h
    linarith only [mul_le_mul_of_nonneg_left (hf.upper h) hk]
  · intro x
    rw [he]
    exact hd x
  · intro z x y a b h
    rw [he, he]
    convert mul_le_mul_of_nonneg_left (hf.compare h) hk using 1 <;> ring

theorem Profile.attach (hf : Profile P l f) {g : ℝ → ℝ} {s : ℝ}
    (hg : Profile P 1 g) (hs : 0 ≤ s) :
    Profile P (l+s) (fun x => f x+s*g x) := by
  simpa only [mul_one] using hf.add (hg.smul hs)

end JointEntropy.Pairing
