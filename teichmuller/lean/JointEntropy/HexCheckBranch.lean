import JointEntropy.HexCheckDefs

/-! The interval branch must certify either an endpoint or two strict
inequalities justifying the stationary formula. Thus an undecided
comparison cannot be used to evaluate the clipped root. -/

namespace JointEntropy.Hex.Check
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo_holds)

theorem face_holds : face.Holds 2.0472 := by
  unfold face
  convert (holds_q 20472).div (holds_q 10000) using 1
  norm_num

private theorem branch_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem branch_two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num

theorem unitRho_holds : unitRho.Holds Hex.ρ := by
  have hd : (q 157).Holds 0.157 := by convert holds_q 157 using 1; norm_num
  exact hd.div (branch_two.mul logTwo_holds)

variable {F A D S L N K G X Y : I} {f a d s l₀ n k g l r : ℝ} {h : List I}

private theorem branch_crest (hF : F.Holds f) (ha : A.Holds a) (hD : D.Holds d)
    (hk : K.Holds k) (hg : G.Holds g) (hl : X.Holds l) (hr : Y.Holds r)
    (hc : ((F*(q 1000+A)).le (q 2000*K) || D.le G ||
      ((q 2000*K).lt (F*(q 1000+A)) && G.lt D)) = true) :
    let w := F*(q 1000+A)
    let t := q 2000*K
    let root := t*(A+G)/((w-t)*(D-G))
    let y := if w.le t || D.le G then Y else -((-X).cap (-(Y.cap root)))
    y.Holds (crest f a d g k l r) := by
  let W := F*(q 1000+A)
  let T := q 2000*K
  have hw := hF.mul (branch_one.add ha)
  have ht := branch_two.mul hk
  dsimp only
  by_cases he : (W.le T || D.le G) = true
  · rw [ite_eq_left he]
    rcases (Bool.or_eq_true _ _).mp he with h₁ | h₂
    · rw [crest, ite_eq_left (hw.le ht h₁)]
      exact hr
    · simpa only [crest, peak, ite_eq_left (hD.le hg h₂), ite_self] using hr
  obtain ⟨hw', hd'⟩ := (Bool.and_eq_true _ _).mp (((Bool.or_eq_true _ _).mp hc).resolve_left he)
  rw [ite_eq_right he, crest, ite_eq_right (ht.lt hw hw').not_ge, peak,
    ite_eq_right (hg.lt hD hd').not_ge]
  have hroot := (ht.mul (ha.add hg)).div ((hw.sub ht).mul (hD.sub hg))
  have hs := (hl.neg.cap (hr.cap hroot).neg).neg
  have eq (x y : ℝ) : -min (-x) (-y) = max x y := by
    rcases le_total x y with hxy | hxy
    · rw [min_eq_right (neg_le_neg hxy), max_eq_right hxy, neg_neg]
    rw [min_eq_left (neg_le_neg hxy), max_eq_left hxy, neg_neg]
  simpa only [eq] using hs

theorem branch_sound (hF : F.Holds f) (ha : A.Holds a) (hD : D.Holds d) (hs : S.Holds s)
    (hL : L.Holds l₀) (hN : N.Holds n) (hk : K.Holds k) (hg : G.Holds g)
    (hl : X.Holds l) (hr : Y.Holds r) (hc : branch F A D S L N K G X Y h = true) :
    Branch f a d s l₀ n k g l r := by
  simp only [branch, Bool.and_eq_true] at hc
  obtain ⟨⟨hsep,hmax⟩,hends⟩ := hc
  have hu := branch_one.add ha
  have hw := hF.mul hu
  constructor
  · have hy := branch_crest hF ha hD hk hg hl hr hsep
    have hq := (hD.mul hy).add ((branch_one.sub hy).mul hg)
    have hlog := (hu.div (ha.add hq)).log (hint h 0)
    exact ((hw.mul hlog).add ((branch_two.mul hk).mul (hy.log (hint h 1)))).le hs hmax
  · intro hz
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hends
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hends.resolve_left (fun hp => (hg.pos hp).ne' hz)
    have hleft := hw.mul ((hu.div (ha.add (hD.mul hl))).log (hint h 2))
    have hright := hw.mul ((hu.div (ha.add (hD.mul hr))).log (hint h 3))
    have hprice := hL.div unitRho_holds
    exact ⟨(hleft.sub (hprice.mul (branch_one.sub hl))).le hs h₁,
      (hright.sub (hprice.mul (branch_one.sub hr))).le hs h₂,
      (hleft.sub (hN.div unitRho_holds)).le hs h₃⟩

end JointEntropy.Hex.Check

