import JointEntropy.PairProfile

/-! Affine continuation across nested backgrounds. From three genuine
corner penalties the fourth is an upper bound by submodularity. The same
step a can thus be used on both paths. -/
noncomputable section
open Set
namespace JointEntropy.Pairing
variable {l d a b t : ℝ} {P : Plan} {f g j : ℝ → ℝ}

theorem Step.comp (ha : Step P a) : Comp.Step a :=
  ⟨(neg_le_neg P.hd.2).trans ha.1, ha.2⟩

private theorem geometry (hl : 0 < l) (h0 : Valid l d)
    (ha : Step P a) (hb : Step P b) (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) :
    let z := Real.log (l+t) - Real.log l
    let x := 1+d/l-a
    let y := 1+(d+b*t)/(l+t)-a
    Pair P.d z x y (tag l d) (tag (l+t) (d+b*t)) := by
  intro z x y
  have ht' := add_pos_of_pos_of_nonneg hl ht
  have hr : Real.exp (-z) = l/(l+t) := by
    rw [show -z = Real.log l-Real.log (l+t) by unfold z;ring, Real.exp_sub,
      Real.exp_log hl, Real.exp_log ht']
  have hx := h0.ratio hl
  have hy := hv.ratio ht'
  have hgap : x-y ≤ slack P.d z := by
    have he : x-y = (d/l-b)*(1-l/(l+t)) := by
      dsimp only [x,y]
      field_simp
      ring
    rw [he,slack,hr]
    exact mul_le_mul_of_nonneg_right (by unfold L; linarith only [hx.2, hb.1,Real.log_two_lt_d9])
      (sub_nonneg.mpr ((div_le_one ht').mpr (le_add_of_nonneg_right ht)))
  have hL (w : ℝ) (hw : w ∈ Icc 0 (Real.log 2)) :
      1+w-a ∈ Icc 0 (L P.d) := by
    unfold L
    constructor <;> linarith only [hw.1, hw.2, ha.1, ha.2, Real.log_two_lt_d9]
  refine ⟨sub_nonneg.mpr (Real.log_le_log hl (le_add_of_nonneg_right ht)), hL _ hx,
    hL _ hy, by linarith only [hgap], Comp.axis_mono hl h0 hb.comp ht hv, ?_⟩
  dsimp only [tag, Comp.tag,z,x,y] at hgap ⊢
  linarith only [hgap]

private theorem cancel {x y z c m n r G H : ℝ} (hl : 0 < l) (ht : 0 ≤ t)
    (hy : 0 ≤ y) (hr : 1 ≤ r) (hg : z+x-y ≤ H-G)
    (h : x*(m-l) - l/(l+t)*y*(n-l) ≤ l*(z+c)) :
    G+x*(m/l) ≤ H+y*((n+t*r)/(l+t)) + c := by
  have hp := add_pos_of_pos_of_nonneg hl ht
  apply le_of_mul_le_mul_left _ hl
  field_simp at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hg (mul_pos hl hp).le,
    mul_nonneg (mul_nonneg (mul_nonneg hl.le ht) hy) (sub_nonneg.mpr hr)]

theorem margin_le (hf : Profile P l f) (hg : Profile P 1 g) (hj : Profile P 1 j)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step P a) (hb : Step P b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) :
    margin l d a f g ≤ margin (l+t) (d+b*t) a (fun z => f z+t*j z) g + P.μ := by
  let z := Real.log (l+t) - Real.log l
  have h := geometry hl h0 ha hb ht hv
  have hm := hf.compare h
  have hr : Real.exp (-z) = l/(l+t) := by
    rw [show -z = Real.log l-Real.log (l+t) by unfold z;ring, Real.exp_sub,
      Real.exp_log hl, Real.exp_log (by positivity)]
  rw [hr] at hm
  have he (x) := ((hf.diff x).fun_add ((hj.diff x).const_mul t)).deriv
  rw [margin, margin, he]
  refine cancel hl ht h.hy.1 (hj.bounds _).1 ?_ hm
  have hd := hg.lower h.move
  dsimp only [tag, Comp.tag] at hd ⊢
  linarith only [hd]

end JointEntropy.Pairing
