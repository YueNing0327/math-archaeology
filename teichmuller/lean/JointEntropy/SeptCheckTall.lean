import JointEntropy.SeptTallCells
import JointEntropy.SeptFunded
import JointEntropy.SeptWindow
import JointEntropy.SeptBridge

/-! Every accepted tall cell supplies one physical cutoff and two
simultaneous reserves L, N. A nonpositive or invalid cutoff hint selects
the limiting case η=0, independently of the credit branch. -/
namespace JointEntropy.Sept.Check
open Set JointEntropy.Cert
open JointEntropy.Grid.Adaptive (D₀ H₂)

private theorem qt_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem qt_alpha : (q 700).Holds 0.70 := by convert holds_q 700 using 1; norm_num
private theorem qt_A : (q 11140).Holds 11.14 := by convert holds_q 11140 using 1; norm_num
private theorem qt_rem : (q 300).Holds 0.30 := by convert holds_q 300 using 1; norm_num
private theorem qt_loss : (q 1125).Holds (9/8) := by convert holds_q 1125 using 1; norm_num
private theorem qt_entropy : (q 900).Holds 0.90 := by convert holds_q 900 using 1; norm_num
private theorem qt_F : (q 1776).Holds 1.776 := by convert holds_q 1776 using 1; norm_num

private theorem low_le_of_pos {A : I} {a : ℝ} (ha : A.Holds a) (hp : A.low.pos = true) :
    v A.lo ≤ a := (ha ((Bool.and_eq_true _ _).mp hp).1).1

private theorem fund_window {l r z p b η e s₀ : ℝ} {L R A G T M N E : I} {h : List I}
    (hl : L.Holds l) (hr : R.Holds r) (he : E.Holds e) (hl0 : 0 ≤ l) (hr1 : r ≤ 1)
    (hb : b ∈ Icc l r) (hb0 : 0 < b) (hη : 0 ≤ η)
    (ha : A.Holds (1-1.776*midShortH p z)) (hD : G.Holds (D₀ plan η p z))
    (hS : T.Holds s₀) (hs : s₀ ≤ Grid.Adaptive.S plan η p z)
    (hM : M.Holds (1-9/8*1.776*midShortH p z))
    (hN : N.Holds (v M.lo-0.90*H₂ plan η p z))
    (hc : window A.low G.low T.low M.low N.low L R E h = true) : Funded p z b := by
  have hw := window_sound A.holds_low G.holds_low T.holds_low M.holds_low N.holds_low
    hl hr he hl0 hr1 hc
  simp only [window, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨ha₀, hd₀⟩, hs₀⟩, hm₀⟩, hn₀⟩, _⟩, _⟩ := hc
  have ha' := low_le_of_pos ha ha₀
  have hd' := low_le_of_pos hD hd₀
  have hs' := (low_le_of_pos hS hs₀).trans hs
  exact ⟨η, v M.lo, v N.lo, hη, hw.ha.trans_le ha', hw.hD.le.trans hd',
    hw.hs.le.trans hs', hw.hL, low_le_of_pos hM hm₀, hw.hN, low_le_of_pos hN hn₀,
    hw.sound ha' hd' hs' hb hb0⟩

theorem tall_sound {l r z p b : ℝ} {L R Z P : Cert.I} {h : List Cert.I}
    (hl : L.Holds l) (hr : R.Holds r) (hz : Z.Holds z) (hp : P.Holds p)
    (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (hb : b ∈ Icc l r) (hb0 : 0 < b)
    (hz0 : 0 < z) (hp1 : 1 < p) (hc : tall L R Z P h = true) : Sept.Funded p z b := by
  let η := (hint h 0).low
  let e := (hint h 1).low
  let one := q 1000
  let A := q 11140
  let α := q 700
  let g := one-one/P
  let τ := (one/Z).pow P (hint h 2)
  let X := (one+τ).pow g (hint h 3)
  let H := (X/Z-τ)/g
  let ai := one-q 1776*H
  let M := one-q 1125*q 1776*H
  have he : e.Holds (v (hint h 1).lo) := (hint h 1).holds_low
  have hg : g.Holds (Tall.gamma p) := qt_one.sub (qt_one.div hp)
  have ht : τ.Holds (Tall.tau p z) := (qt_one.div hz).pow hp (hint h 2)
  have hX : X.Holds (Tall.X p z) := (qt_one.add ht).pow hg (hint h 3)
  obtain ⟨hh, h₂₀, hd₀, hs₀⟩ := coefficients_zero_tall hp1 hz0
  have hH : H.Holds (midShortH p z) := by
    rw [hh]
    exact ((hX.div hz).sub ht).div hg
  have ha : ai.Holds (1-1.776*midShortH p z) := qt_one.sub (qt_F.mul hH)
  have hM : M.Holds (1-9/8*1.776*midShortH p z) := qt_one.sub ((qt_loss.mul qt_F).mul hH)
  simp only [tall] at hc
  split at hc
  · rename_i hηp
    let η₀ := v (hint h 0).lo
    let x := (η*A/Z).pow P (hint h 4)
    let U := (one+one/x).pow (-g) (hint h 5)
    let H' := α*A*(one-U)*X/(g*Z)
    let G := q 300*X+α*(X/(one+x).pow g (hint h 6))
    let T := α*X*x.low/(η*(one+x.low).pow g (hint h 7))-τ
    let N := M.low-q 900*H'
    obtain ⟨hxpos, hw⟩ := (Bool.and_eq_true _ _).mp hc
    have hη : η.Holds η₀ := (hint h 0).holds_low
    have hη₀ : 0 < η₀ := hη.pos hηp
    obtain ⟨_, hh₂, hd, hs⟩ := coefficients_eq hp1 hz0 hη₀
    have hx : x.Holds (Tall.x η₀ p z) := ((hη.mul qt_A).div hz).pow hp (hint h 4)
    have hU : U.Holds (Tall.R η₀ p z) := (qt_one.add (qt_one.div hx)).pow hg.neg (hint h 5)
    have hH' : H'.Holds (H₂ plan η₀ p z) := by
      rw [hh₂]
      exact (((qt_alpha.mul qt_A).mul (qt_one.sub hU)).mul hX).div (hg.mul hz)
    have hN : N.Holds (v M.lo-0.90*H₂ plan η₀ p z) :=
      M.holds_low.sub (qt_entropy.mul hH')
    have hD : G.Holds (D₀ plan η₀ p z) := by
      rw [hd]
      exact (qt_rem.mul hX).add (qt_alpha.mul (hX.div ((qt_one.add hx).pow hg (hint h 6))))
    have hT := (((qt_alpha.mul hX).mul x.holds_low).div
      (hη.mul ((qt_one.add x.holds_low).pow hg (hint h 7)))).sub ht
    have hlow := tall_s_lower hp1 hz0 hη₀ (x.holds_low.pos hxpos)
      (hx ((Bool.and_eq_true _ _).mp hxpos).1).1
    exact fund_window (T := T) hl hr he hl0 hr1 hb hb0 hη₀.le ha hD hT
      (hlow.trans_eq hs.symm) hM hN hw
  · have hD : (q 300*X).Holds (D₀ plan 0 p z) := by
      rw [hd₀]
      exact qt_rem.mul hX
    have hT : (α*A*X/Z-τ).Holds (Grid.Adaptive.S plan 0 p z) := by
      rw [hs₀]
      exact (((qt_alpha.mul qt_A).mul hX).div hz).sub ht
    have hN : M.low.Holds (v M.lo-0.90*H₂ plan 0 p z) := by
      rw [h₂₀, mul_zero, sub_zero]
      exact M.holds_low
    exact fund_window hl hr he hl0 hr1 hb hb0 le_rfl ha hD hT le_rfl hM hN hc

end JointEntropy.Sept.Check
