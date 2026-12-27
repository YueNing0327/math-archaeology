import JointEntropy.CompFlow
import JointEntropy.TenCompRange
import JointEntropy.TenCompProfile

/-! Differentiate the moving ten-dimensional price by freezing the
profile at the current mass. The geometry of the increasing tag and
the right-derivative comparison are dimension independent. -/
noncomputable section
namespace JointEntropy.Ten.Comp
open Set Filter
open scoped Topology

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
  have hprofile := moving_profile hf hg hs (JointEntropy.Comp.axis_deriv (d := d) (b := a) hl)
    (JointEntropy.Comp.axis_deriv_pos hl hv ha)
  have hr : ratio l d a s ∈ Icc (0:ℝ) (Real.log 2) := hv.ratio hl
  have hcost := refund_deriv hl hr
  convert hprofile.fun_add hcost.hasDerivWithinAt using 1
  · rfl
  · simp only [margin, ratio, JointEntropy.Comp.ratio, JointEntropy.Comp.axis]
    ring

end JointEntropy.Ten.Comp
end
