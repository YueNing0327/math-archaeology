import JointEntropy.HexMarginBase
import JointEntropy.HexMarginEnergy

/-! Weighted margin inequality for the six-dimensional small-height
branch. The hypotheses on r,v pertain to the vertical row; the length
l and defect d instead describe the smaller horizontal background. -/
open Set JointEntropy.Pairing
namespace JointEntropy.Hex

theorem weighted_margin {p z b l d a b₁ t ξ r v m G : ℝ} {f g₁ j : ℝ → ℝ}
    (hf : Profile chargePlan l f) (_hg₁ : Profile chargePlan 1 g₁) (hj : Profile chargePlan 1 j)
    (hl : 0 < l) (h0 : Valid l d) (ha : Step chargePlan a) (hb₁ : Step chargePlan b₁)
    (ht : 0 ≤ t) (hv : Valid (l+t) (d+b₁*t)) (hcap : l+t ≤ 1)
    (hFine : Fine l f) (hg' : g₁ = fun x => price (x+ξ)) (hG : 0 ≤ G)
    (hd : d ≤ G + 0.157*b) (hg : 0 ≤ g p z) (he : Energy p z b)
    (hb : b ∈ Ioc (0:ℝ) 1) (hv0 : 0 < v) (hm0 : 0 ≤ m)
    (hm : m ≤ r-v) (hmv : m ≤ 9*v) (hvl : v ≤ r/2)
    (hξ : ξ = -Real.log r + 2*Real.log 2*(v/r)) :
    (m+v)*(margin l d a f g₁ - g p z * (G/b)) ≤
      m*margin (l+t) (d+b₁*t) a (fun z => f z+t*j z) g₁ + allow p z b ξ r v := by
  obtain ⟨y,hy,hsolo,hgap⟩ := margin_bounds hf hj hl h0 ha hb₁ ht hv hFine hg'
  have hy' : y ≤ -Real.log l := by
    linarith only [hy.2, Real.log_nonpos (add_nonneg hl.le ht) hcap]
  have hL : l ∈ Ioc (0:ℝ) 1 := ⟨hl, (le_add_of_nonneg_right ht).trans hcap⟩
  have hd' : l*(d/l) ≤ G+0.157*b := (mul_div_cancel₀ _ hl.ne').trans_le hd
  have h := margin_energy hL (h0.ratio hl) hy.1 hy' hG hd' hg he hb hv0 hm0 hm hmv hvl hξ
  dsimp only at h
  linarith only [h, mul_le_mul_of_nonneg_left hsolo hv0.le, mul_le_mul_of_nonneg_left hgap hm0]

end JointEntropy.Hex
