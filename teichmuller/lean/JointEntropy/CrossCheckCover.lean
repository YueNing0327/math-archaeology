import JointEntropy.CrossCheckDefs
import JointEntropy.CrossCheckReal
import JointEntropy.CrossPaid

/-! Pass from the closed subdivision to the high-scalar rectangles.
Cells lying strictly below the small threshold or above the diagonal
cannot contain a tested point. Every other cell pays both chord ends. -/
open Set JointEntropy.Cert
namespace JointEntropy.Cross.Check

private theorem zero_ok : (q 0).Holds 0 := by convert holds_q 0 using 1; norm_num
private theorem one_ok : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem three_ok : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
private theorem four_ok : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
private theorem c_ok : (q 300).Holds 0.30 := by convert holds_q 300 using 1; norm_num
private theorem beta_ok : (q 850).Holds 0.85 := by convert holds_q 850 using 1; norm_num

variable {J L C B R : Cert.I} {j l b r : ℝ}

theorem checked (hj : J.Holds j) (hl : L.Holds l) (hc : C.Holds (Cross.cap l))
    (hb : B.Holds b) (hr : R.Holds r) (hb' : 0 < b)
    (ht : Covered (test J L C B R) (bounds 0 1000) (bounds 0 1000)) :
    Checked j l b r := by
  intro s a hs ha
  have h01 (x : ℝ) (hx : x ∈ Icc 0 1) : (bounds 0 1000).Holds x :=
    bounds_holds (by norm_num; exact hx)
  obtain ⟨S,A,_,hS,hA,he⟩ := ht.sound
    (h01 s ⟨le_trans (by norm_num) hs.1, hs.2⟩) (h01 a ⟨ha.1,ha.2.trans hs.2⟩)
  let u := max (max (v S.lo) (v A.lo)) (1/64)
  let z := v S.hi
  let x := v A.lo
  let y := min (v A.hi) z
  simp only [test, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨⟨⟨⟨hsok,haok⟩,hx⟩,hz⟩,hp⟩ := he
  have hv1 : z ≤ 1 := S.holds_high.le one_ok hz
  have hx0 : 0 ≤ x := zero_ok.le A.holds_low hx
  have hv : s ≤ z := (hS hsok).2
  have hxa : x ≤ a := (hA haok).1
  have hus : u ≤ s := max_le (max_le (hS hsok).1 (hxa.trans ha.2)) hs.1
  have hay : a ≤ y := le_min (hA haok).2 (ha.2.trans hv)
  refine ⟨u,z,x,y,⟨hus,hv⟩,⟨hxa,hay⟩,
    ⟨le_trans (by norm_num : (0:ℝ) ≤ 1/64) (le_max_right _ _),hus.trans hs.2⟩,
    hv1,hx0,(min_le_right _ _).trans hv1,?_⟩
  rcases hp with (hp|hp) | ⟨h₀,h₁⟩
  · exact False.elim ((S.holds_high.lt tiny_sound hp).not_ge (hs.1.trans hv))
  · exact False.elim ((S.holds_high.lt A.holds_low hp).not_ge (hxa.trans (ha.2.trans hv)))
  have hU := mx_sound (mx_sound S.holds_low A.holds_low) tiny_sound
  have hV := S.holds_high
  have hX := A.holds_low
  have hY := A.holds_high.cap hV
  have hT := htop_sound hl hc hY
  have hF := hlow_sound hl hX
  have hbase := (((one_ok.sub hU).mul hT).add ((three_ok.sub hU).mul hY)).sub
    ((mx_sound zero_ok (hU.sub hY)).mul (ulow_sound hV))
  have hrate := (beta_ok.add (hX.div hV)).add
    (hj.mul (((hF.add c_ok).sub (omega_sound hV)).add (hl.mul hX)))
  have hE := (mx_sound zero_ok
    (((hV.add (hj.mul hr)).add (hT.div hl)).sub one_ok)).div four_ok
  intro t ht e he
  rcases he with rfl | rfl
  · simp only [lineC, lineR, zero_mul, add_zero, sub_zero]
    exact paid_sound hb hr hX hrate hbase hb' hx0 ht h₀
  · have hrate' := hrate.sub ((hj.mul hE).mul hl)
    have hbase' := hbase.add (hE.mul ((hl.mul (hV.sub one_ok)).add hT))
    rw [lineR, mul_sub j, ← mul_assoc j, ← add_sub_assoc]
    exact paid_sound hb hr hX hrate' hbase' hb' hx0 ht h₁

end JointEntropy.Cross.Check
