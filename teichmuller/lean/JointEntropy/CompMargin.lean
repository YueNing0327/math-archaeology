import JointEntropy.CompProfile
import JointEntropy.CompAxis

/-! Replace the changing slope by a single lower model anchored at the
initial right derivative. Only the old labels pay a semiconvexity loss. -/
noncomputable section
open Set
namespace JointEntropy.Comp

variable {l d a b s t : ℝ} {f g j : ℝ → ℝ}

theorem Profile.attach (hf : Profile l f) (hg : Profile 1 g) (hs : 0 ≤ s) :
    Profile (l+s) (fun x => f x+s*g x) := by
  simpa only [mul_one] using hf.add (hg.smul hs)

private theorem attached_lower (hf : Profile l f) (hj : Profile 1 j)
    (hl : 0 < l) (ht : 0 ≤ t) {x y : ℝ} (hxy : x ≤ y) :
    1+l/(l+t)*(derivWithin f (Ioi x) x/l-1-0.153*(y-x)) ≤
      derivWithin (fun z => f z+t*j z) (Ioi y) y / (l+t) := by
  have hd := ((hf.right y).fun_add ((hj.right y).const_mul t)).derivWithin
    (uniqueDiffWithinAt_Ioi y)
  have hpos : 0 < l+t := by positivity
  have he : 1+l/(l+t)*(derivWithin f (Ioi x) x/l-1-0.153*(y-x)) =
      (derivWithin f (Ioi x) x - 0.153*l*(y-x) + t)/(l+t) := by
    field_simp
    ring
  rw [he, hd]
  exact div_le_div_of_nonneg_right (add_le_add (hf.right_le hxy)
    (le_mul_of_one_le_right ht (hj.right_bounds y).1)) hpos.le

theorem margin_gain (hf : Profile l f) (hg : Profile 1 g) (hj : Profile 1 j)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step a) (hb : Step b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) :
    let m := derivWithin f (Ioi (tag l d)) (tag l d)/l-1
    m ∈ Icc (0:ℝ) 0.377 ∧
    model l d a b m t - model l d a b m 0 ≤
      margin (l+t) (d+b*t) a (fun z => f z+t*j z) g - margin l d a f g := by
  intro m
  have hbound := hf.right_bounds (tag l d)
  have hm : 1 ≤ derivWithin f (Ioi (tag l d)) (tag l d)/l :=
    (one_le_div hl).mpr hbound.1
  have hm' : derivWithin f (Ioi (tag l d)) (tag l d)/l ≤ 1.377 :=
    (div_le_iff₀ hl).mpr hbound.2
  refine ⟨⟨sub_nonneg.mpr hm, by unfold m; linarith only [hm']⟩, ?_⟩
  have hR := axis_mono hl h0 hb ht hv
  have hpos : 0 ≤ 1+ratio l d b t-a := by
    have hv₀ : 0 ≤ ratio l d b t := (hv.ratio (by positivity)).1
    linarith only [ha.2, hv₀, Real.log_two_lt_d9]
  have h₁ := mul_le_mul_of_nonneg_left (attached_lower hf hj hl ht hR) hpos
  have h₂ := hg.lower hR
  have hstart : model l d a b m 0 = tag l d +
      (1+d/l-a)*(derivWithin f (Ioi (tag l d)) (tag l d)/l) + edge a (d/l) := by
    simp [model, ratio, axis, hl.ne', m]
  rw [hstart]
  dsimp only [model, margin, m, ratio, axis] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end JointEntropy.Comp

