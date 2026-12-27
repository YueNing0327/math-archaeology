import JointEntropy.HexHighCells
import JointEntropy.HexCheckWitness
import JointEntropy.HexWindow
import JointEntropy.HexBridge

/-! Verify the selected kernel row and the rounded-down reserve.
The integer tag is untrusted: a finite cutoff must pass 1 ≤ Q*x,
and the old kernel is used for every tag outside the seven new rows. -/
namespace JointEntropy.Hex.Check
open Set JointEntropy.Cert
open Grid.Refined (plan capAt)

variable {A A₀ D S L R₀ R₁ W T X : Cert.I} {h : List Cert.I}
  {a a₀ d s L₀ l r p z b η x : ℝ}

private theorem witness_reserve_ok {N K Md Mg E G : I}
    (hc : witness A A₀ D S L N.low K Md Mg E G R₀ R₁ h = true) : N.ok = true := by
  simp only [witness, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hbase,_⟩,_⟩,_⟩,_⟩ := hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hsign,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hbase
  exact ((Bool.and_eq_true _ _).mp hsign.1.2).1

private theorem hold_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem hold_max : (q 300).Holds 0.30 := by convert holds_q 300 using 1; norm_num

theorem permit_sound {old : Bool} {Q : ℝ} {C δ : ℤ}
    (ha : A.Holds a) (ha₀ : A₀.Holds a₀) (hD : D.Holds d) (hs : S.Holds s)
    (hL : L.Holds L₀) (hl : R₀.Holds l) (hr : R₁.Holds r)
    (hW : W.Holds (weight old η p z))
    (hrow : Triple old Q ((C:ℝ)/1000) ((δ:ℝ)/1000)) (hcap : Q = 0 ∨ capAt plan η p z ≤ Q)
    (hη : 0 ≤ η) (hd : d ≤ wideD η p z) (hd1 : wideD η p z ≤ 1) (hs' : s ≤ wideS η p z)
    (hh : 0 ≤ midShortH p z) (ha' : a ≤ 1-midShortH p z)
    (ha₀' : a₀ ≤ 1-2.0472*midShortH p z) (hL' : L₀ ≤ room p z)
    (hp : 1 < p) (hz : 0 < z) (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (hb : b ∈ Icc l r)
    (hb0 : 0 < b) (hc : permit A A₀ D S L R₀ R₁ W (q C) (q δ) h = true) :
    Large p z b := by
  let md := (hint h 0).low
  let mg := (hint h 1).low
  let k₀ := (hint h 2).low
  let k := if k₀.pos then k₀ else L
  let e := (hint h 3).low
  let g := (hint h 4).low
  let N := L-q C*W+q δ*((q 300*W).cap (R₀*md))
  change witness A A₀ D S L N.low k md mg e g R₀ R₁ (h.drop 5) = true at hc
  have hk : k.Holds (if k₀.pos then v (hint h 2).lo else L₀) := by
    unfold k
    split
    · exact (hint h 2).holds_low
    · exact hL
  have hw := witness_sound ha ha₀ hD hs hL N.holds_low hk (hint h 0).holds_low
    (hint h 1).holds_low (hint h 3).holds_low (hint h 4).holds_low hl hr hl0 hr1 hc
  have hN := (hL.sub ((holds_q C).mul hW)).add
    ((holds_q δ).mul ((hold_max.mul hW).cap (hl.mul (hint h 0).holds_low)))
  exact hw.sound ⟨⟨η,old,Q,_,_,hη,hrow,hcap,hd,hd1,hs',
    (hN (witness_reserve_ok hc)).1⟩, hh, ha', ha₀', hL'⟩ hp hz hb hb0

/-- The limiting infinite cutoff has zero old-kernel weight. -/
theorem permit_zero_sound
    (ha : A.Holds a) (ha₀ : A₀.Holds a₀) (hD : D.Holds d) (hs : S.Holds s)
    (hL : L.Holds L₀) (hl : R₀.Holds l) (hr : R₁.Holds r)
    (hd : d ≤ wideD 0 p z) (hd1 : wideD 0 p z ≤ 1) (hs' : s ≤ wideS 0 p z)
    (hh : 0 ≤ midShortH p z) (ha' : a ≤ 1-midShortH p z)
    (ha₀' : a₀ ≤ 1-2.0472*midShortH p z) (hL' : L₀ ≤ room p z)
    (hp : 1 < p) (hz : 0 < z) (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (hb : b ∈ Icc l r)
    (hb0 : 0 < b) (hc : permit A A₀ D S L R₀ R₁ (q 0) (q 974) (q 400) h = true) :
    Large p z b := by
  have hW : (q 0).Holds (weight true 0 p z) := by
    rw [weight_true_zero hp]
    simpa using holds_q 0
  exact permit_sound (Q := 0) ha ha₀ hD hs hL hl hr hW (by norm_num [Triple])
    (Or.inl rfl) le_rfl hd hd1 hs' hh ha' ha₀' hL' hp hz hl0 hr1 hb hb0 hc

theorem choose_sound {tag : ℤ}
    (ha : A.Holds a) (ha₀ : A₀.Holds a₀) (hD : D.Holds d) (hs : S.Holds s)
    (hL : L.Holds L₀) (hl : R₀.Holds l) (hr : R₁.Holds r)
    (hT : T.Holds (weight false η p z)) (hW : W.Holds (weight true η p z))
    (hx : X.Holds x) (hx0 : 0 < x) (hcap : capAt plan η p z = 1/x)
    (hη : 0 ≤ η) (hd : d ≤ wideD η p z) (hd1 : wideD η p z ≤ 1) (hs' : s ≤ wideS η p z)
    (hh : 0 ≤ midShortH p z) (ha' : a ≤ 1-midShortH p z)
    (ha₀' : a₀ ≤ 1-2.0472*midShortH p z) (hL' : L₀ ≤ room p z)
    (hp : 1 < p) (hz : 0 < z) (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (hb : b ∈ Icc l r)
    (hb0 : 0 < b) (hc : choose A A₀ D S L R₀ R₁ T W X tag h = true) :
    Large p z b := by
  have fine {Q C δ : ℤ}
      (htest : ((q 1000).le (q Q*X) && permit A A₀ D S L R₀ R₁ T (q C) (q δ) h) = true)
      (hrow : Triple false ((Q:ℝ)/1000) ((C:ℝ)/1000) ((δ:ℝ)/1000)) : Large p z b := by
    obtain ⟨hQ, hpermit⟩ := (Bool.and_eq_true _ _).mp htest
    have hq := hold_one.le ((holds_q Q).mul hx) hQ
    exact permit_sound ha ha₀ hD hs hL hl hr hT hrow
      (Or.inr (hcap.trans_le ((div_le_iff₀ hx0).mpr hq)))
      hη hd hd1 hs' hh ha' ha₀' hL' hp hz hl0 hr1 hb hb0 hpermit
  simp only [choose] at hc
  split at hc
  · exact permit_sound (Q := 0) ha ha₀ hD hs hL hl hr hT (by norm_num [Triple])
      (Or.inl rfl) hη hd hd1 hs' hh ha' ha₀' hL' hp hz hl0 hr1 hb hb0 hc
  split at hc
  · exact fine hc (by norm_num [Triple])
  split at hc
  · exact fine hc (by norm_num [Triple])
  split at hc
  · exact fine hc (by norm_num [Triple])
  split at hc
  · exact fine hc (by norm_num [Triple])
  split at hc
  · exact fine hc (by norm_num [Triple])
  split at hc
  · exact fine hc (by norm_num [Triple])
  exact permit_sound (Q := 0) ha ha₀ hD hs hL hl hr hW (by norm_num [Triple])
    (Or.inl rfl) hη hd hd1 hs' hh ha' ha₀' hL' hp hz hl0 hr1 hb hb0 hc

end JointEntropy.Hex.Check
