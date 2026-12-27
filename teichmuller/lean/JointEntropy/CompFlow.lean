import JointEntropy.CompPaths
import JointEntropy.CompAxis
import JointEntropy.CompPhi
import JointEntropy.CompProfile
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Right derivatives along compensation flows

An increasing axis approaches a profile from its right even at the price
switches. A comparison on [s,t] followed by s ↓ 0 uses only continuity
at the initial time; no right derivative there is needed.
-/

noncomputable section
namespace JointEntropy.Comp
open Set Filter
open scoped Topology

theorem right_mono {f m : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hc : ContinuousOn f (Icc 0 t))
    (hd : ∀ s ∈ Ioo 0 t, HasDerivWithinAt f (m s) (Ioi s) s)
    (hm : ∀ s ∈ Ioo 0 t, 0 ≤ m s) : f 0 ≤ f t := by
  rcases ht.eq_or_lt with rfl | ht
  · exact le_rfl
  have h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    (hc 0 (left_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ht)
  apply le_of_tendsto h0
  filter_upwards [Ioc_mem_nhdsGT ht] with s hs
  have hsub (x : ℝ) (hx : x ∈ Ico s t) : x ∈ Ioo (0:ℝ) t :=
    ⟨hs.1.trans_le hx.1, hx.2⟩
  exact image_le_of_deriv_right_le_deriv_boundary (f := fun _ => f s) (f' := fun _ => 0)
    continuousOn_const (fun x _ => (hasDerivAt_const x (f s)).hasDerivWithinAt)
    (B := f) (B' := m) le_rfl (hc.mono (Icc_subset_Icc_left hs.1.le))
    (fun x hx => (hd x (hsub x hx)).Ici_of_Ioi) (fun x hx => hm x (hsub x hx))
    (right_mem_Icc.mpr hs.2)

/-- Local one-sided chain rule; the inner map need not be globally monotone. -/
private theorem comp_right {f u : ℝ → ℝ} {s a b : ℝ}
    (hf : HasDerivWithinAt f b (Ioi (u s)) (u s))
    (hu : HasDerivAt u a s) (ha : 0 < a) :
    HasDerivWithinAt (fun t => f (u t)) (b*a) (Ioi s) s := by
  have hm : u ⁻¹' Ioi (u s) ∈ 𝓝[>] s := by
    have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp hu).2
    filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds ha)] with t ht hgt
    have hpos : 0 < _root_.slope u s t := hgt
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr (mem_Ioi.mp ht)), zero_mul] at hpos
    exact sub_pos.mp hpos
  exact (hf.comp s (hu.hasDerivWithinAt (s := u ⁻¹' Ioi (u s)))
    (mapsTo_preimage u (Ioi (u s)))).mono_of_mem_nhdsWithin hm

/-- Freeze the added profile at s. The residual (t-s)g(u(t)) contributes
only its value term g(u(s)); the frozen part contributes the full slope. -/
private theorem moving_profile {l a s : ℝ} {f g u : ℝ → ℝ}
    (hf : Profile l f) (hg : Profile 1 g) (hs : 0 ≤ s)
    (hu : HasDerivAt u a s) (ha : 0 < a) :
    HasDerivWithinAt (fun t => f (u t) + t*g (u t))
      (g (u s) + derivWithin (fun z => f z + s*g z) (Ioi (u s)) (u s)*a)
      (Ioi s) s := by
  have h₁ := comp_right ((hf.add (hg.smul hs)).right (u s)) hu ha
  have h₂ := ((hasDerivAt_id' s).sub_const s).hasDerivWithinAt.fun_mul
    (comp_right (hg.right (u s)) hu ha)
  convert h₁.fun_add h₂ using 1
  · funext t
    ring
  · ring

/-- The moving profile and the primitive of the compensation curvature
have the prescribed combined marginal charge for every admissible step. -/
theorem flow_deriv {l d a s : ℝ} {f g : ℝ → ℝ}
    (hl : 0 < l+s) (hv : Valid (l+s) (d+a*s)) (ha : Step a)
    (hf : Profile l f) (hg : Profile 1 g) (hs : 0 ≤ s) :
    HasDerivWithinAt (flow l d a f g)
      (margin (l+s) (d+a*s) a (fun z => f z+s*g z) g) (Ioi s) s := by
  have hprofile := moving_profile hf hg hs (axis_deriv (d := d) (b := a) hl)
    (axis_deriv_pos hl hv ha)
  have hr : ratio l d a s ∈ Icc (0:ℝ) (Real.log 2) := hv.ratio hl
  have hcost := ((hasDerivAt_id' s).const_add l).mul
    ((phi_deriv hr).comp s (ratio_deriv (d := d) (b := a) hl))
  convert hprofile.fun_add hcost.hasDerivWithinAt using 1
  · rfl
  · simp only [margin, edge, axis, ratio, Function.comp_apply]
    field_simp

end JointEntropy.Comp
end
