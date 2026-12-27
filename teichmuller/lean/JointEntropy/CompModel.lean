import JointEntropy.CompPaths
import JointEntropy.CompAxis
import JointEntropy.CompPhi
import JointEntropy.CompMixed
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Compression with a frozen incoming slope. The scaled initial slope
may become negative. Both its derivative and the derivative of the
compensating edge are kept, so the mixed criterion applies exactly. -/
noncomputable section
open Set
namespace JointEntropy.Comp

variable {l d a b t m : ℝ}

private def scaledSlope (l d b m s : ℝ) : ℝ :=
  l/(l+s)*(m-0.153*(axis l d b s-tag l d))

private def modelDerivative (l d a b m s : ℝ) : ℝ :=
  let u := ratio l d b s
  let x := 1+u-a
  let y := 1+u-b
  (1 + midRequired u*(1-x)*(1-y) -
    ((x+y-1)*scaledSlope l d b m s + x*y*(0.153*(l/(l+s))))) / (l+s)

private theorem model_deriv_aux {s : ℝ} (h : 0 < l+s)
    (hu : ratio l d b s ∈ Icc 0 (Real.log 2))
    (hq : HasDerivAt (ratio l d b) ((b-ratio l d b s)/(l+s)) s)
    (hr : HasDerivAt (axis l d b) ((1+ratio l d b s-b)/(l+s)) s) :
    HasDerivAt (model l d a b m) (modelDerivative l d a b m s) s := by
  have hw : HasDerivAt (fun z => l/(l+z)) (-(l/(l+s))/(l+s)) s := by
    convert (hasDerivAt_const s l).div ((hasDerivAt_id' s).const_add l) h.ne' using 1
    field_simp
    ring
  have hslope : HasDerivAt (scaledSlope l d b m)
      ((-scaledSlope l d b m s - (l/(l+s))*0.153*(1+ratio l d b s-b))/(l+s)) s := by
    convert hw.mul (((hr.sub_const (tag l d)).const_mul 0.153).const_sub m) using 1
    · rfl
    unfold scaledSlope
    ring
  have hx := (hq.const_add 1).sub_const a
  have he := (edge_deriv hu a).comp s hq
  convert (hr.add (hx.mul (hslope.const_add 1))).add he using 1
  · rfl
  dsimp only [modelDerivative]
  ring

/-- The model is increasing across the whole admissible affine segment,
including possible saturation of either displacement bound. -/
theorem model_monotoneOn (hl : 0 < l) (h0 : Valid l d) (ha : Step a) (hb : Step b)
    (hv : Valid (l+t) (d+b*t)) (hm : m ∈ Icc (0:ℝ) 0.377) :
    MonotoneOn (model l d a b m) (Icc 0 t) := by
  have hder (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) :
      HasDerivAt (model l d a b m) (modelDerivative l d a b m s) s := by
    have h := add_pos_of_pos_of_nonneg hl hs.1
    exact model_deriv_aux h ((h0.mix hv hs).ratio h) (ratio_deriv h) (axis_deriv h)
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := modelDerivative l d a b m)
    (convex_Icc 0 t) (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hder s (interior_subset hs)).hasDerivWithinAt) ?_
  intro s hs
  have hs' : s ∈ Icc (0:ℝ) t := interior_subset hs
  have hv' := h0.mix hv hs'
  have h := add_pos_of_pos_of_nonneg hl hs'.1
  have hu : ratio l d b s ∈ Icc 0 (Real.log 2) := hv'.ratio h
  have hscale : scaledSlope l d b m s ∈ Icc (-0.30:ℝ) 0.377 :=
    axis_scale_bounds hl h0 hb hs'.1 hv' hm
  have hcoef : 0.153*(l/(l+s)) ∈ Icc (0:ℝ) 0.153 :=
    ⟨by positivity, mul_le_of_le_one_right (by norm_num)
      ((div_le_one h).mpr (le_add_of_nonneg_right hs'.1))⟩
  exact div_nonneg (sub_nonneg.mpr (mixed_model hu hscale hcoef ha hb)) h.le

theorem model_mono (hl : 0 < l) (h0 : Valid l d) (ha : Step a) (hb : Step b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) (hm : m ∈ Icc (0:ℝ) 0.377) :
    model l d a b m 0 ≤ model l d a b m t :=
  model_monotoneOn hl h0 ha hb hv hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

end JointEntropy.Comp

