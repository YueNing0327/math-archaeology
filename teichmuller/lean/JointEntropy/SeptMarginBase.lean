import JointEntropy.SeptDefs
import JointEntropy.PairMargin

open Set JointEntropy.Pairing
namespace JointEntropy.Sept
variable {l d a b t ξ q r m v : ℝ} {P : Pairing.Plan} {f g j : ℝ → ℝ}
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

theorem margin_gap (hFine : Fine l f) (hf : Profile chargePlan l f) (hg : Profile chargePlan 1 g) (hj : Profile chargePlan 1 j)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step chargePlan a) (hb : Step chargePlan b)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) :
    margin l d a f g ≤ margin (l+t) (d+b*t) a (fun z => f z+t*j z) g + drop (Real.log (l+t)-Real.log l) := by
  let z := Real.log (l+t) - Real.log l
  have h := geometry hl h0 ha hb ht hv
  have hm := hFine h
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


theorem margin_solo (hq : admissible q) (hf : Profile chargePlan l f)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step chargePlan a)
    (ht : 0 ≤ t) (hcap : l+t ≤ 1) (ξ : ℝ) :
    margin l d a f (fun x => Low.price (tariff hq) (x+ξ)) ≤
      premium ξ - (Real.log (l+t)-Real.log l) := by
  have hlog := Real.log_nonpos (add_pos_of_pos_of_nonneg hl ht).le hcap
  have hl' : Real.log l ≤ 0 := (Real.log_le_log hl (le_add_of_nonneg_right ht)).trans hlog
  have hrat := h0.ratio hl
  have ha₁ : -(1/6:ℝ) ≤ a := ha.1
  have hp₀ : 0 ≤ 1+d/l-a := by linarith only [hrat.1,ha.2,Real.log_two_lt_d9]
  have hd : deriv f (tag l d)/l ≤ 1+0.776 := (div_le_iff₀ hl).mpr (hf.bounds _).2
  have hm := positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.776)
    (show tag l d + ξ ≤ ξ-d/l by unfold tag Comp.tag; linarith only [hl'])
  have hc := positivePrice_slope_le (by norm_num : (1:ℝ) ≤ 1.776)
    (show ξ-Real.log 2 ≤ ξ-d/l by linarith only [hrat.2])
  have hn : 0 ≤ (tariff hq).B (-(tag l d+ξ)) :=
    negativePrice_nonneg (by linarith only [hq.1]) (by norm_num) _ _
  unfold margin
  change 1+(tag l d+ξ)+positivePrice 1.776 (tag l d+ξ) - (tariff hq).B (-(tag l d+ξ)) +
    (1+d/l-a)*(deriv f (tag l d)/l) ≤ _
  have he : tag l d = Real.log l-d/l := rfl
  unfold premium
  linarith only [he,hlog,hm,hc,ha₁,Real.log_two_lt_d9,hn,mul_le_mul_of_nonneg_left hd hp₀]

end JointEntropy.Sept
