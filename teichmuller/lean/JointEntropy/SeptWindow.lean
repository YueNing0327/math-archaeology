import JointEntropy.SeptTallCells

/-! Real soundness of each seven-dimensional width window. The
checker must separate the two branches of the clipped stationary point.
For a positive credit, we certify the actual refund, not a free parameter. -/

namespace JointEntropy.Sept.Check
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo logTwo_holds)

variable {A D S L N R₀ R₁ E G : Cert.I} {a d s l₀ n l r e g : ℝ} {h : List Cert.I}

private theorem zero : (q 0).Holds 0 := by simpa using holds_q 0
private theorem one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem twelve : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num
private theorem factor : (q 1776).Holds 1.776 := by convert holds_q 1776 using 1; norm_num
private theorem rho : (q 1000/(q 12000*logTwo)).Holds (JointEntropy.rate (1/6)) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show JointEntropy.rate (1/6) = 1/(12*Real.log 2) by
    unfold JointEntropy.rate
    field_simp
    ring]
  exact one.div (twelve.mul logTwo_holds)

private theorem crest_point (ha : A.Holds a) (hD : D.Holds d) (hL : L.Holds l₀)
    (hl : R₀.Holds l) (hr : R₁.Holds r) (hg : G.Holds g)
    (hc : D.le G = true ∨ G.lt D = true) :
    let root := q 2000*L*(A+G)/((q 1776*(q 1000+A)-q 2000*L)*(D-G))
    let y := if D.le G then R₁ else -((-R₀).cap (-(R₁.cap root)))
    y.Holds (peak 1.776 a d g l₀ l r) := by
  dsimp only [peak]
  by_cases h : D.le G = true
  · rw [ite_eq_left h, ite_eq_left (hD.le hg h)]
    exact hr
  have ht := hg.lt hD (hc.resolve_left h)
  rw [ite_eq_right h, ite_eq_right ht.not_ge]
  have hk := two.mul hL
  have hw := factor.mul (one.add ha)
  have hroot := (hk.mul (ha.add hg)).div ((hw.sub hk).mul (hD.sub hg))
  have hs := (hl.neg.cap (hr.cap hroot).neg).neg
  have eq (x y : ℝ) : -min (-x) (-y) = max x y := by
    rcases le_total x y with ht | ht
    · rw [min_eq_right (neg_le_neg ht), max_eq_right ht, neg_neg]
    rw [min_eq_left (neg_le_neg ht), max_eq_left ht, neg_neg]
  simpa only [eq] using hs

theorem crest_sound (ha : A.Holds a) (hD : D.Holds d) (hs : S.Holds s) (hL : L.Holds l₀)
    (hl : R₀.Holds l) (hr : R₁.Holds r) (hg : G.Holds g)
    (hc : crest A D S L R₀ R₁ G h = true) :
    logBranch 1.776 a d g l₀ (peak 1.776 a d g l₀ l r) ≤ s := by
  simp only [crest, Bool.and_eq_true, Bool.or_eq_true] at hc
  have hy := crest_point ha hD hL hl hr hg hc.1
  have hq := (hD.mul hy).add ((one.sub hy).mul hg)
  have hu := one.add ha
  have hlog := (hu.div (ha.add hq)).log (hint h 0)
  exact (((factor.mul hu).mul hlog).add ((two.mul hL).mul (hy.log (hint h 1)))).le hs hc.2

theorem plain_sound (ha : A.Holds a) (hD : D.Holds d) (hs : S.Holds s) (hL : L.Holds l₀)
    (hN : N.Holds n) (hl : R₀.Holds l) (hr : R₁.Holds r)
    (hc : plain A D S L N R₀ R₁ h = true) :
    PlainMargin a d s l₀ n l r := by
  simp only [plain, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hleft,hright⟩,hcut⟩,hcrest⟩ := hc
  have hu := one.add ha
  have hw := factor.mul hu
  have hf := hw.mul ((hu.div (ha.add (hD.mul hl))).log (hint h 0))
  have ht := hw.mul ((hu.div (ha.add (hD.mul hr))).log (hint h 1))
  have hA := twelve.mul logTwo_holds
  have hAL := hA.mul hL
  exact ⟨(hf.sub (hAL.mul (one.sub hl))).le hs hleft,
    (ht.sub (hAL.mul (one.sub hr))).le hs hright, (hf.sub (hA.mul hN)).le hs hcut,
    crest_sound ha hD hs hL hl hr zero hcrest⟩

theorem credit_sound (ha : A.Holds a) (hD : D.Holds d) (hs : S.Holds s) (hL : L.Holds l₀)
    (hN : N.Holds n) (hl : R₀.Holds l) (hr : R₁.Holds r) (he : E.Holds e) (ha₀ : 0 < a)
    (hc : credit A D S L N R₀ R₁ E h = true) :
    CreditMargin a d s l₀ n l r := by
  simp only [credit, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hl₀,he₀⟩,hpool⟩,hmax⟩,hcut⟩,hcrest⟩ := hc
  have hi := one.sub hl
  have hx := two.mul rho
  have hterm := ((hx.mul hL).mul (hl.log (hint h 0))).div hi
  have hcap₁ := ((hL.cap (hN.div hi)).add hterm).div (one.add hx)
  have hcap₂ := (ha.mul ((one.add ((hD.mul hl).div ha)).log (hint h 1))).div hi
  have hg := (he.div factor).mul (one.sub (he.div ((two.mul factor).mul ha)))
  have hm := he.le (factor.mul ha) hmax
  exact ⟨hl.pos hl₀, e, refund 1.776 a e, he.pos he₀, he.le hcap₁ hpool,
    hm, he.le hcap₂ hcut, ⟨refund_nonneg (by norm_num) ha₀ (he.pos he₀).le hm, le_rfl⟩,
    crest_sound ha hD hs hL hl hr hg hcrest⟩

theorem window_sound (ha : A.Holds a) (hD : D.Holds d) (hs : S.Holds s) (hL : L.Holds l₀)
    (hN : N.Holds n) (hl : R₀.Holds l) (hr : R₁.Holds r) (he : E.Holds e)
    (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (hc : window A D S L N R₀ R₁ E h = true) :
    WindowCheck a d s l₀ n l r := by
  simp only [window, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨ha₀,hD₀⟩,hs₀⟩,hL₀⟩,hN₀⟩,hw⟩,hm⟩ := hc
  refine ⟨ha.pos ha₀, hD.pos hD₀, hs.pos hs₀, hL.pos hL₀, hN.pos hN₀,
    (two.mul hL).lt (factor.mul (one.add ha)) hw, hl0, hr1, ?_⟩
  split at hm
  · exact Or.inr (credit_sound ha hD hs hL hN hl hr he (ha.pos ha₀) hm)
  exact Or.inl (plain_sound ha hD hs hL hN hl hr hm)

end JointEntropy.Sept.Check
