import JointEntropy.SeptMarginBase
import JointEntropy.SeptDrop

open JointEntropy.Pairing
namespace JointEntropy.Sept

theorem weighted_margin {q l d a b t ξ r v m : ℝ} {f g j : ℝ → ℝ}
    (hq : admissible q) (hf : Profile chargePlan l f) (hg : Profile chargePlan 1 g)
    (hj : Profile chargePlan 1 j) (hl : 0 < l) (h0 : Valid l d) (ha : Step chargePlan a)
    (hb : Step chargePlan b) (ht : 0 ≤ t) (hv : Valid (l+t) (d+b*t)) (hcap : l+t ≤ 1)
    (hFine : Fine l f) (hg' : g = (fun x => Low.price (tariff hq) (x+ξ)))
    (hv0 : 0 ≤ v) (hm0 : 0 ≤ m) (hm : m ≤ r-v) (hmv : m ≤ A₀*v) (hvl : v ≤ r/2) :
    (m+v)*margin l d a f g ≤ m*margin (l+t) (d+b*t) a (fun z=>f z+t*j z) g+fee ξ r v := by
  have hy := sub_nonneg.mpr (Real.log_le_log hl (le_add_of_nonneg_right ht))
  have h := margin_solo hq hf hl h0 ha ht hcap ξ
  rw [← hg'] at h
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left (margin_gap hFine hf hg hj hl h0 ha hb ht hv) hm0,
    mul_le_mul_of_nonneg_left h hv0,move_le hy hv0 hm0 hm hmv hvl]

end JointEntropy.Sept
