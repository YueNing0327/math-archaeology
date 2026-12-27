import JointEntropy.HexCheckBranch

/-! Soundness of the six-dimensional width witness. The zero-credit
branch requires exact equality of both e and g; it does not assume
a positive left endpoint. -/

namespace JointEntropy.Hex.Check
open JointEntropy.Cert

theorem eqI_sound {A B : I} {a b : ℝ} (ha : A.Holds a) (hb : B.Holds b)
    (hc : eqI A B = true) : a = b := by
  rw [eqI, Bool.and_eq_true] at hc
  exact le_antisymm (ha.le hb hc.1) (hb.le ha hc.2)

private theorem w_zero : (q 0).Holds 0 := by simpa using holds_q 0
private theorem w_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem w_two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem w_half : (q 500).Holds (1/2) := by convert holds_q 500 using 1; norm_num

theorem witness_sound {A A₀ D S L N K Md Mg E G R₀ R₁ : Cert.I}
    {a a₀ d s l₀ n k md mg e g l r : ℝ} {h : List Cert.I}
    (ha : A.Holds a) (ha₀ : A₀.Holds a₀) (hD : D.Holds d) (hs : S.Holds s)
    (hL : L.Holds l₀) (hN : N.Holds n) (hk : K.Holds k) (hmd : Md.Holds md)
    (hmg : Mg.Holds mg) (he : E.Holds e) (hg : G.Holds g)
    (hl : R₀.Holds l) (hr : R₁.Holds r) (hl0 : 0 ≤ l) (hr1 : r ≤ 1)
    (hc : witness A A₀ D S L N K Md Mg E G R₀ R₁ h = true) :
    Window a a₀ d s l₀ n k md mg e g l r := by
  simp only [witness, Bool.and_eq_true, Bool.or_eq_true] at hc
  obtain ⟨⟨⟨⟨hbase,hpool⟩,hzero⟩,hfull⟩,hhalf⟩ := hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hsign,hmg'⟩,hmode⟩,hgain⟩,he'⟩,hemax⟩,hg'⟩,hgmax⟩ := hbase
  obtain ⟨⟨⟨⟨⟨ha',ha₀'⟩,hD'⟩,hL'⟩,hN'⟩,hk'⟩ := hsign
  have hmg₀ := w_zero.le hmg hmg'
  have hi := w_one.sub hl
  have hln := hl.log (hint h 0)
  have hρ := w_two.mul unitRho_holds
  have hmode' : Modes md mg := by
    rcases hmode with ⟨hx,hy⟩|⟨hx,hy⟩
    · have h₁ : (q 320).Holds 0.32 := by convert holds_q 320 using 1; norm_num
      exact Or.inl ⟨eqI_sound hmd hmg hx, hmg₀, hmg.le h₁ hy⟩
    have h₂ : (q 115).Holds 0.115 := by convert holds_q 115 using 1; norm_num
    exact Or.inr ⟨eqI_sound hmd w_zero hx, hmg₀, hmg.le h₂ hy⟩
  have hpaid : r*g ≤ a*(1-Real.exp (-(r*e/(2.0472*a)))) := by
    rcases hpool with ⟨hu,hv⟩|⟨_,hv⟩
    · simp [eqI_sound he w_zero hu, eqI_sound hg w_zero hv]
    have hp := ((hr.mul he).div (face_holds.mul ha)).neg.exp
    exact (hr.mul hg).le (ha.mul (w_one.sub hp)) hv
  have hcap := ha₀.mul ((w_one.add ((hD.mul hl).div ha₀)).log (hint h 1))
  refine ⟨ha.pos ha', ha₀.pos ha₀', hD.pos hD', hL.pos hL', hN.pos hN', hk.pos hk',
    hl0, hr1, hmode', ?_,
    ⟨w_zero.le he he', he.le (face_holds.mul ha) hemax⟩,
    ⟨w_zero.le hg hg', hg.le w_half hgmax⟩, hpaid,
    (((hi.mul hmg).add (hl.mul hmd)).add (he.mul hi)).le hcap hzero,
    ?_, branch_sound face_holds ha hD hs hL hN hk hg hl hr hfull, ?_⟩
  · rcases hgain with hx|⟨hx,hy⟩
    · exact Or.inl (hk.le hL hx)
    exact Or.inr ⟨hl.pos hx, ((hk.sub hL).mul hln.neg).le (hmg.mul hi) hy⟩
  · rcases hpool with ⟨hu,hv⟩|⟨⟨⟨hx,hy⟩,hz⟩,_⟩
    · exact Or.inl ⟨eqI_sound he w_zero hu, eqI_sound hg w_zero hv⟩
    have hterm := ((hρ.mul hk).mul hln).div hi
    have hbound := ((hL.cap (hN.div hi)).add hterm).div (w_one.add hρ)
    exact Or.inr ⟨hl.pos hx, hl.lt w_one hy, he.le hbound hz⟩
  · rcases hhalf with hx|hx
    · exact Or.inl (eqI_sound hmd w_zero hx)
    exact Or.inr (branch_sound w_one ha hD (hs.sub (w_two.mul hmd)) hL hN hk hg hl hr hx)

end JointEntropy.Hex.Check
