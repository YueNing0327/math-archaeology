import JointEntropy.HexGeoValueDefs
import JointEntropy.HexCheckBranch

/-! Sound evaluation of each real patch. The interval index fixes only
the facet; the same facet works on either sign and at all sample points.
Logarithm hints need no correctness hypotheses. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert
open JointEntropy.Hex.Check (face_holds)
open JointEntropy.Hex.ReserveMid (zero one maxI maxI_sound price_sound)

private theorem m_holds : M₀.Holds M := by
  unfold M₀
  convert face_holds.sub one using 1
  norm_num [M]

private theorem logF_holds : logF.Holds (Real.log F) :=
  face_holds.log _

private theorem positive_exact (x : ℝ) :
    let t := min (Real.log F) (max 0 x)
    positivePrice F x = Real.exp t - 1 - t + M*max 0 (x-Real.log F) := by
  have hf : 0 < F := by norm_num [F]
  have hlog : 0 ≤ Real.log F := Real.log_nonneg (by norm_num [F])
  dsimp only
  unfold positivePrice
  rcases le_or_gt x 0 with h|h
  · rw [ite_eq_left h, max_eq_left h, min_eq_right hlog,
      max_eq_left (sub_nonpos.mpr (h.trans hlog)), Real.exp_zero]
    ring
  rw [ite_eq_right h.not_ge, max_eq_right h.le]
  rcases le_or_gt x (Real.log F) with hx|hx
  · rw [ite_eq_left hx, min_eq_right hx, max_eq_left (sub_nonpos.mpr hx)]
    ring
  rw [ite_eq_right hx.not_ge, min_eq_left hx.le, max_eq_right (sub_nonneg.mpr hx.le),
    Real.exp_log hf, show M = F-1 by norm_num [M,F]]

private theorem plus_sound {A : I} {x : ℝ} (hx : A.Holds x) :
    (plus A).Holds (positivePrice F x) := by
  rw [positive_exact]
  have ht := logF_holds.cap (maxI_sound zero hx)
  exact ((ht.exp.sub one).sub ht).add (m_holds.mul (maxI_sound zero (hx.sub logF_holds)))

private theorem facet_choice (i : ℤ) :
    ∃ a k, Face a k ∧ (al i).Holds a ∧ (kd i).Holds k := by
  by_cases h : i = 0
  · subst i
    exact ⟨0,0,.inl ⟨rfl,rfl⟩,by simpa only [al,ite_true] using zero,
      by simpa only [kd,ite_true] using zero⟩
  rw [al, kd, ite_eq_right h, ite_eq_right h]
  by_cases h' : i = 1
  · rw [ite_eq_left h', ite_eq_left h']
    refine ⟨M,0.52,.inr (.inl ⟨rfl,rfl⟩),m_holds,?_⟩
    convert holds_q 520 using 1
    norm_num
  rw [ite_eq_right h', ite_eq_right h']
  have h67 : (q 67).Holds 0.067 := by convert holds_q 67 using 1; norm_num
  refine ⟨M-0.067,0.38,.inr (.inr ⟨rfl,rfl⟩),m_holds.sub h67,?_⟩
  convert holds_q 380 using 1
  norm_num

private theorem tax_sound {R U : I} {r u : ℝ} (hr : R.Holds r) (hu : U.Holds u)
    (hr0 : 0 ≤ r) (h : I) :
    (if R.le (q 0) then q 0 else R*(U.log h+U)).Holds (r*(Real.log u+u)) := by
  split
  · rename_i hc
    rw [le_antisymm (hr.le zero hc) hr0, zero_mul]
    exact zero
  exact hr.mul ((hu.log h).add hu)

private theorem negative_sound {A : I} {x : ℝ} (hx : A.Holds x) (h : I) :
    (plus A - ReserveMid.priceI (maxI (q 0) (-A)) h).Holds (sixP sixNegative x) := by
  have hn := price_sound (maxI_sound zero hx.neg) (le_max_left _ _) h
  have he : sixNegative (max 0 (-x)) = sixNegative (-x) := by
    rcases le_total 0 (-x) with h'|h'
    · rw [max_eq_right h']
    rw [max_eq_left h', sixNegative_of_nonpos le_rfl, sixNegative_of_nonpos h']
  rw [he] at hn
  exact (plus_sound hx).sub hn

theorem value_sound (i : ℤ) :
    ∃ a k, Face a k ∧ ∀ (pos : Bool) {N R M U Y T : I} {n r m u y t : ℝ},
      N.Holds n → R.Holds r → M.Holds m → U.Holds u → Y.Holds y → T.Holds t →
      0 ≤ r → 0 ≤ t → ∀ h : List I,
      (value pos N R M U Y T i h).Holds (patch pos a k n r m u y t) := by
  obtain ⟨a,k,hface,ha,hk⟩ := facet_choice i
  refine ⟨a,k,hface,?_⟩
  intro pos N R M U Y T n r m u y t hn hr hm hu hy ht hr0 ht0 h
  have hd : (q 157).Holds 0.157 := by convert holds_q 157 using 1; norm_num
  have hV := one.add (hy.neg.exp.mul (hd.add hu))
  have hsum := (one.add hd).add hu
  have hT := (hy.add hsum).sub hV
  have hD := ((hsum.mul m_holds).sub hy).sub ((hy.neg.exp.mul hV).mul (ha.sub (hk.mul hT)))
  have htax := tax_sound hr hu hr0 (hint h 0)
  have hbase := (((hsum.mul m_holds).add hu).add (hn.mul hD)).sub htax
  cases pos
  · have hB := price_sound ht ht0 (hint h 1)
    have hP := negative_sound (hT.sub ht) (hint h 2)
    exact ((hbase.add ((hr.sub one).mul ht)).sub ((one.add hn).mul hB)).sub (hn.mul hP)
  · have hC := ((one.add hm).mul ((one.add hm).log (hint h 1))).sub hm
    have hJ := (hm.mul hT).add ((one.sub (hm.div m_holds)).mul (plus_sound hT))
    exact ((hbase.sub (((one.sub hr).add hm).mul (hu.add hy))).sub hC).sub (hn.mul hJ)

end JointEntropy.Hex.Eval.Check
