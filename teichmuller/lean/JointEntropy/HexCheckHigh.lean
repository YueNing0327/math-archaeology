import JointEntropy.HexCheckChoice
import JointEntropy.HexBridge

/-! The tall-window checker certifies all b in its closed cell.
The finite branch rounds x down simultaneously in numerator and
denominator only for the coefficient s. The zero-scale branch does
not evaluate any inverse power of x. -/

namespace JointEntropy.Hex.Check
open Set JointEntropy.Cert

private theorem one_h : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem three_h : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
private theorem scale_h : (q 11700).Holds 11.70 := by convert holds_q 11700 using 1; norm_num
private theorem share_h : (q 650).Holds 0.65 := by convert holds_q 650 using 1; norm_num
private theorem rest_h : (q 350).Holds 0.35 := by convert holds_q 350 using 1; norm_num

private theorem left_le {X : I} {x : ℝ} (hX : X.Holds x) (hok : X.low.ok = true) :
    v X.lo ≤ x := (hX hok).1

theorem high_sound {l r z p b : ℝ} {L R Z P : I} {h : List I}
    (hl : L.Holds l) (hr : R.Holds r) (hz : Z.Holds z) (hp : P.Holds p)
    (hl0 : 0 ≤ l) (hr1 : r ≤ 1) (hb : b ∈ Icc l r) (hb0 : 0 < b)
    (hz0 : 2.78 ≤ z) (hp' : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hc : highTest L R Z P h = true) : Large p z b := by
  let η := (hint h 0).low
  let tag := (hint h 1).lo / 10^28
  let one := q 1000
  let A := q 11700
  let α := q 650
  let γ := one-one/P
  let τ := (one/Z).pow P (hint h 2)
  let X := (one+τ).pow γ (hint h 3)
  let H := (X/Z-τ)/γ
  let a := one-H
  let a₀ := one-face*H
  let L₀ := one-(one+unitRho)*face*H
  let T := α*A*X/Z
  simp only [highTest, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨_, ha⟩, ha₀⟩, hL⟩, htest⟩ := hc
  have hp₁ : 1 < p := by linarith only [hp'.1]
  have hz₁ : 0 < z := by linarith only [hz0]
  have hγ : γ.Holds (Tall.gamma p) := one_h.sub (one_h.div hp)
  have hτ : τ.Holds (Tall.tau p z) := (one_h.div hz).pow hp (hint h 2)
  have hX : X.Holds (Tall.X p z) := (one_h.add hτ).pow hγ (hint h 3)
  have hH : H.Holds (midShortH p z) := by
    rw [(base_eq hp₁ hz₁).1]
    exact ((hX.div hz).sub hτ).div hγ
  have hT : T.Holds (Tall.T p z) := ((share_h.mul scale_h).mul hX).div hz
  have hh : 0 ≤ midShortH p z := (Sept.h_mem hp₁ hz₁).1
  have ha' : v a.lo ≤ 1-midShortH p z := left_le (one_h.sub hH) ha
  have ha₀' : v a₀.lo ≤ 1-2.0472*midShortH p z := left_le (one_h.sub (face_holds.mul hH)) ha₀
  have hL' : v L₀.lo ≤ room p z :=
    left_le (one_h.sub (((one_h.add unitRho_holds).mul face_holds).mul hH)) hL
  by_cases he : η.pos = true
  · let u := v (hint h 0).lo
    let x := (η*A/Z).pow P (hint h 4)
    let W := T*(one-(one+one/x).pow (-γ) (hint h 5))/γ
    let D := q 350*X+α*(X/(one+x).pow γ (hint h 6))
    let s := α*X*x.low/(η*(one+x.low).pow γ (hint h 7))-τ
    rw [ite_eq_left he] at htest
    change ((q 3000).le (η*A) && x.pos && D.low.ok && s.low.ok &&
      choose a.low a₀.low D.low s.low L₀.low L R T W x tag (h.drop 8)) = true at htest
    simp only [Bool.and_eq_true] at htest
    obtain ⟨⟨⟨⟨hscale,hx⟩,hd⟩,hs⟩,hchoose⟩ := htest
    have hη : η.Holds u := (hint h 0).holds_low
    have hu := hη.pos he
    have hsu : 3 ≤ u*11.70 := three_h.le (hη.mul scale_h) hscale
    have hx' : x.Holds (Tall.x u p z) := ((hη.mul scale_h).div hz).pow hp (hint h 4)
    have hW : W.Holds (weight true u p z) := by
      rw [weight_true hp₁ hz₁ hu]
      exact (hT.mul (one_h.sub ((one_h.add (one_h.div hx')).pow hγ.neg (hint h 5)))).div hγ
    have hD : D.Holds (Tall.D u p z) :=
      (rest_h.mul hX).add (share_h.mul (hX.div ((one_h.add hx').pow hγ (hint h 6))))
    have hs' : s.Holds (0.65*Tall.X p z*v x.lo/(u*(1+v x.lo)^Tall.gamma p)-Tall.tau p z) :=
      (((share_h.mul hX).mul x.holds_low).div
        (hη.mul ((one_h.add x.holds_low).pow hγ (hint h 7)))).sub hτ
    have hxl := x.holds_low.pos hx
    have hxu := (hx' ((Bool.and_eq_true _ _).mp hx).1).1
    obtain ⟨hcap, hd', hs''⟩ := coefficients_eq hp₁ hz₁ hu
    exact choose_sound a.holds_low a₀.holds_low D.holds_low s.holds_low L₀.holds_low hl hr
      (by rw [weight_false hp₁ hz₁ u]; exact hT) hW hx' (hx'.pos hx) hcap hu.le
      ((left_le hD hd).trans_eq hd'.symm) (wideD_le_one hp' hz0 (Or.inr hsu))
      (((left_le hs' hs).trans (tall_s_lower hp₁ hz₁ hu hxl hxu)).trans_eq hs''.symm)
      hh ha' ha₀' hL' hp₁ hz₁ hl0 hr1 hb hb0 hchoose
  · let D := q 350*X
    let s := T-τ
    rw [ite_eq_right he] at htest
    change (D.low.ok && s.low.ok && permit a.low a₀.low D.low s.low L₀.low L R
      (q 0) (q 974) (q 400) (h.drop 4)) = true at htest
    simp only [Bool.and_eq_true] at htest
    obtain ⟨⟨hd,hs⟩,hpermit⟩ := htest
    obtain ⟨_, hd', hs'⟩ := coefficients_zero_tall hp₁ hz₁
    exact permit_zero_sound a.holds_low a₀.holds_low D.holds_low s.holds_low L₀.holds_low hl hr
      ((left_le (rest_h.mul hX) hd).trans_eq hd'.symm) (wideD_le_one hp' hz0 (Or.inl rfl))
      ((left_le (hT.sub hτ) hs).trans_eq hs'.symm)
      hh ha' ha₀' hL' hp₁ hz₁ hl0 hr1 hb hb0 hpermit

end JointEntropy.Hex.Check
