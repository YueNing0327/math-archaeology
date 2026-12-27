import JointEntropy.HexGeoCube
import JointEntropy.HexGeoChord
import JointEntropy.HexGeoValue

/-! A successful tiling pays the full three-variable interpolation error.
The facet is fixed by each leaf before the corner is selected, and all
interval comparisons refer to the actual closed real endpoints. -/

namespace JointEntropy.Hex.Eval.Check
open Set JointEntropy.Cert
open JointEntropy.Hex.Check (face_holds)
open JointEntropy.Hex.ReserveMid (zero one)

private theorem cap_holds : (q 6932 / q 10000).Holds 0.6932 := by
  convert (holds_q 6932).div (holds_q 10000) using 1
  norm_num

private theorem pay_sound (p : Bool) {N : I} {n : ℝ} (hn : N.Holds n) (U Y T : I) :
    (pay p N U Y T).Holds (toll p n (v U.hi-v U.lo) (v Y.hi-v Y.lo) (v T.hi-v T.lo)) := by
  have h18 : (q 18000).Holds 18 := by convert holds_q 18000 using 1; norm_num
  have h8 : (q 8000).Holds 8 := by convert holds_q 8000 using 1; norm_num
  have h52 : (q 520).Holds 0.52 := by convert holds_q 520 using 1; norm_num
  have hd : (if p then q 0 else (q 1000+N)*q 520+N*Hex.Check.face).Holds (bendT p n) := by
    cases p
    · exact ((one.add hn).mul h52).add (hn.mul face_holds)
    · exact zero
  have hu := U.holds_high.sub U.holds_low
  have hy := Y.holds_high.sub Y.holds_low
  have ht := T.holds_high.sub T.holds_low
  simp only [toll, sq]
  exact ((((hn.mul face_holds).mul (hu.mul hu)).add ((h18.mul hn).mul (hy.mul hy))).add
    (hd.mul (ht.mul ht))).div h8

variable {p : Bool} {N R M₁ B U Y T : I} {n r m b u y t : ℝ}

private theorem cube_sound {i : ℤ} {h : List I} (hc : cube p N R M₁ B U Y T i h = true)
    (hn : N.Holds n) (hr : R.Holds r) (hm : M₁.Holds m) (hb : B.Holds b)
    (hn' : 0 ≤ n) (hr' : 0 ≤ r) (hm' : m ∈ Icc 0 M)
    (hu : U.Holds u) (hy : Y.Holds y) (ht : T.Holds t) :
    plot p n r m u y t ≤ b := by
  simp only [cube, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hc,h100⟩,h101⟩,h110⟩,h111⟩ := hc
  obtain ⟨⟨⟨⟨hc,h000⟩,h001⟩,h010⟩,h011⟩ := hc
  obtain ⟨⟨⟨⟨⟨⟨⟨huok,hyok⟩,htok⟩,hul⟩,hur⟩,hpos⟩,hyl⟩,htl⟩ := hc
  obtain ⟨a,k,hface,hvalue⟩ := value_sound i
  have hu' := hu huok
  have hy' := hy hyok
  have ht' := ht htok
  have hx : r = 0 ∨ 0 < v U.lo := by
    rcases (Bool.or_eq_true _ _).mp hpos with h₀|h₁
    · exact .inl (le_antisymm (hr.le zero h₀) hr')
    · exact .inr (U.holds_low.pos h₁)
  have ht₀ : 0 ≤ v T.lo := zero.le T.holds_low htl
  have ht₁ : 0 ≤ v T.hi := ht₀.trans (ht'.1.trans ht'.2)
  have hpay := pay_sound p hn U Y T
  have get {A D E : I} {x s w : ℝ} {o : ℕ}
      (ha : A.Holds x) (hd : D.Holds s) (he : E.Holds w) (hw : 0 ≤ w)
      (hcorner : corner p N R M₁ (B-pay p N U Y T) i h A D E o = true) :
      patch p a k n r m x s w + toll p n (v U.hi-v U.lo) (v Y.hi-v Y.lo) (v T.hi-v T.lo) ≤ b :=
    le_sub_iff_add_le.mp
      ((hvalue p hn hr hm ha hd he hr' hw (h.drop o)).le (hb.sub hpay) hcorner)
  refine eight hface hn' hr' hm' (zero.le U.holds_low hul) (U.holds_high.le cap_holds hur)
    hx (zero.le Y.holds_low hyl) hu' hy' ht' ?_
  rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl)
  · exact get U.holds_low Y.holds_low T.holds_low ht₀ h000
  · exact get U.holds_low Y.holds_low T.holds_high ht₁ h001
  · exact get U.holds_low Y.holds_high T.holds_low ht₀ h010
  · exact get U.holds_low Y.holds_high T.holds_high ht₁ h011
  · exact get U.holds_high Y.holds_low T.holds_low ht₀ h100
  · exact get U.holds_high Y.holds_low T.holds_high ht₁ h101
  · exact get U.holds_high Y.holds_high T.holds_low ht₀ h110
  · exact get U.holds_high Y.holds_high T.holds_high ht₁ h111

/-- Soundness of the full recursive cover, including degenerate boxes
and the allowed boundary where the logarithmic multiplier is zero. -/
theorem Tiled.bound (h : Tiled p N R M₁ B U Y T)
    (hn : N.Holds n) (hr : R.Holds r) (hm : M₁.Holds m) (hb : B.Holds b)
    (hn' : 0 ≤ n) (hr' : 0 ≤ r) (hm' : m ∈ Icc 0 M)
    (hu : U.Holds u) (hy : Y.Holds y) (ht : T.Holds t) :
    plot p n r m u y t ≤ b := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨_,_,_,_,_,hu',hy',ht',hbox⟩ := Cut.sound hc hu hy ht
  exact cube_sound hbox hn hr hm hb hn' hr' hm' hu' hy' ht'

end JointEntropy.Hex.Eval.Check
