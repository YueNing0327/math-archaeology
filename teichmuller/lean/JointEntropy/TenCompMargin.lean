import JointEntropy.TenCompProfile
import JointEntropy.CompAxis

/-! Replace the changing slope by a single lower model anchored at the
initial right derivative. Only the old labels pay a slope decay loss. -/
noncomputable section
open Set
namespace JointEntropy.Ten.Comp

variable {l d a b s t : ℝ} {f g j : ℝ → ℝ}

theorem Profile.attach (hf : Profile l f) (hg : Profile 1 g) (hs : 0 ≤ s) :
    Profile (l+s) (fun x => f x+s*g x) := by
  simpa only [mul_one] using hf.add (hg.smul hs)

private theorem attached_lower (hf : Profile l f) (hj : Profile 1 j)
    (hl : 0 < l) (ht : 0 ≤ t) {x y : ℝ} (hxy : x ≤ y) :
    1+l/(l+t)*decay 1 (derivWithin f (Ioi x) x/l-1) (y-x) ≤
      derivWithin (fun z => f z+t*j z) (Ioi y) y / (l+t) := by
  have hd := ((hf.right y).fun_add ((hj.right y).const_mul t)).derivWithin
    (uniqueDiffWithinAt_Ioi y)
  have hpos : 0 < l+t := by positivity
  have he : 1+l/(l+t)*decay 1 (derivWithin f (Ioi x) x/l-1) (y-x) =
      (decay l (derivWithin f (Ioi x) x-l) (y-x) + l + t)/(l+t) := by
    unfold decay
    field_simp
    ring
  rw [he, hd]
  exact div_le_div_of_nonneg_right (add_le_add ((le_sub_iff_add_le).mp (hf.compare hxy))
    (le_mul_of_one_le_right ht (hj.right_bounds y).1)) hpos.le

theorem margin_gain (hf : Profile l f) (hg : Profile 1 g) (hj : Profile 1 j)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step a) (hb : Step b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) :
    let m := derivWithin f (Ioi (tag l d)) (tag l d)/l-1
    m ∈ Icc (0:ℝ) 0.431 ∧
    model l d a b m t - model l d a b m 0 ≤
      margin (l+t) (d+b*t) a (fun z => f z+t*j z) g - margin l d a f g := by
  intro m
  have hbound := hf.right_bounds (tag l d)
  have hm : 1 ≤ derivWithin f (Ioi (tag l d)) (tag l d)/l :=
    (one_le_div hl).mpr hbound.1
  have hm' : derivWithin f (Ioi (tag l d)) (tag l d)/l ≤ 1.431 :=
    (div_le_iff₀ hl).mpr hbound.2
  refine ⟨⟨sub_nonneg.mpr hm, by unfold m; linarith only [hm']⟩, ?_⟩
  have hR := JointEntropy.Comp.axis_mono hl h0 hb ht hv
  have hpos : 0 ≤ 1+ratio l d b t-a := by
    have hv₀ : 0 ≤ ratio l d b t := (JointEntropy.Comp.Valid.ratio hv (by positivity)).1
    linarith only [ha.2, hv₀, Real.log_two_lt_d9]
  have h₁ := mul_le_mul_of_nonneg_left (attached_lower hf hj hl ht hR) hpos
  have h₂ := hg.lower hR
  have hstart : model l d a b m 0 = tag l d +
      (1+d/l-a)*(derivWithin f (Ioi (tag l d)) (tag l d)/l) + edge a (d/l) := by
    have hdec : decay 1 m 0 = m := by
      unfold decay
      rw [mul_zero, Real.exp_zero]
      ring
    simp [model, ratio, axis, JointEntropy.Comp.axis, JointEntropy.Comp.ratio, hl.ne', hdec]
    simp [m]
  rw [hstart]
  dsimp only [model, margin, m, ratio, axis, JointEntropy.Comp.ratio, JointEntropy.Comp.axis] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end JointEntropy.Ten.Comp



