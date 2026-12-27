import JointEntropy.CrossCheckDefs
import JointEntropy.IntervalOps

/-! high-scalar.md §3, (6). A box is paid either by the square test
or by one endpoint. The upper endpoint argument does not require a
nonnegative linear coefficient. -/

namespace JointEntropy.Cross.Check
open Set JointEntropy.Cert

private theorem endpoint {a b x r : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : 0 ≤ (b-x)*(r*x*b-a)) : a/x+x*r ≤ a/b+r*b := by
  field_simp
  linarith only [h]

theorem paid_sound {B R A D C : I} {l u a r c b : ℝ}
    (hl : B.Holds l) (hu : R.Holds u) (ha : A.Holds a) (hr : D.Holds r) (hc : C.Holds c)
    (hp : 0 < l) (ha' : 0 ≤ a) (hb : b ∈ Icc l u) (h : paid B R A D C = true) :
    c ≤ a/b+r*b := by
  have hb' := hp.trans_le hb.1
  have hu' := hb'.trans_le hb.2
  simp only [paid, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (⟨hr0,ht⟩ | ⟨hlo,hc'⟩) | ⟨hhi,hc'⟩
  · have h0 : (q 0).Holds 0 := by convert holds_q 0 using 1; norm_num
    have hr' := h0.le hr hr0
    have hn : 0 ≤ a/b+r*b := by positivity
    rcases ht with ht|ht
    · exact (hc.le h0 ht).trans hn
    have h4 : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
    have hsq := (hc.mul hc).le ((h4.mul ha).mul hr) ht
    have hmul : a/b*(r*b) = a*r := by field_simp
    apply le_of_sq_le_sq _ hn
    linarith only [hsq, hmul, sq_nonneg (a/b-r*b)]
  · have hl' := ha.le ((hr.mul hl).mul hl) hlo
    have hgap : a ≤ r*l*b := by
      apply le_of_mul_le_mul_right _ hp
      linarith only [mul_le_mul_of_nonneg_right hl' hb'.le,
        mul_le_mul_of_nonneg_left hb.1 ha']
    exact (hc.le ((ha.div hl).add (hl.mul hr)) hc').trans
      (endpoint hb' hp (mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hgap)))
  · have hu'' := ((hr.mul hu).mul hu).le ha hhi
    have hgap : r*u*b ≤ a := by
      apply le_of_mul_le_mul_right _ hu'
      linarith only [mul_le_mul_of_nonneg_right hu'' hb'.le,
        mul_le_mul_of_nonneg_left hb.2 ha']
    exact (hc.le ((ha.div hu).add (hu.mul hr)) hc').trans
      (endpoint hb' hu' (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb.2)
        (sub_nonpos.mpr hgap)))

end JointEntropy.Cross.Check
