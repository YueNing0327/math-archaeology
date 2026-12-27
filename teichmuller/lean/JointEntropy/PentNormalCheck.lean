import JointEntropy.CrossCheckReal
namespace JointEntropy.Grid.Pent
open Set JointEntropy.Cert
noncomputable def over (x : ℝ) := 17/19*(1-2*(1-x)^10/(2-x))
private def testAt (X U R C A : I) : Bool :=
  let z := (U-C)*(q 1000-X)+R*X
  (z*z*z).le (A*X*X)
private def upperI (X : I) : I :=
  let t := q 1000-X
  let s := t*t
  let w := s*s
  (q 17000/q 19000)*(q 1000-q 2000*(w*w*s)/(q 2000-X))
private def testBoth (X : I) : Bool :=
  let u := upperI X
  let z := u*(q 1000-X)+q 3000*X
  (z*z).le (q 8000*X) &&
    testAt X u (q 4829) (q 0) (q 108000) &&
    testAt X u (q 4310) (q 100) (q 72000) &&
    testAt X u (q 4000) (q 180) (q 54000)
private def testTree : ℕ → I → Bool
  | 0, X => testBoth X
  | n+1, X => if testBoth X then true else testTree n X.left && testTree n X.right

private theorem certified {n : ℕ} {X : I} {x : ℝ} (h : testTree n X = true)
    (hx : X.Holds x) : ∃ Y, Y.Holds x ∧ testBoth Y = true := by
  induction n generalizing X with
  | zero => exact ⟨X, hx, h⟩
  | succ n ih =>
    rw [testTree] at h
    split at h
    · exact ⟨X,hx,by assumption⟩
    · rw [Bool.and_eq_true] at h
      exact hx.split.elim (ih h.1) (ih h.2)


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem test_pass : testTree 11 (bounds 10 500) = true := by decide +kernel

private theorem oneH : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem twoH : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem upper_sound {X : I} {x : ℝ} (h : X.Holds x) : (upperI X).Holds (over x) := by
  have ht := oneH.sub h
  have hs := ht.mul ht
  have hw := hs.mul hs
  have hg : (q 17000/q 19000).Holds (17/19) := by
    convert (holds_q 17000).div (holds_q 19000) using 1; norm_num
  unfold upperI over
  convert hg.mul (oneH.sub ((twoH.mul ((hw.mul hw).mul hs)).div (twoH.sub h))) using 1
  ring

private theorem at_sound {X U R C A : I} {x u r c a : ℝ} (h : testAt X U R C A = true)
    (hx : X.Holds x) (hu : U.Holds u) (hr : R.Holds r) (hc : C.Holds c) (ha : A.Holds a) :
    ((u-c)*(1-x)+r*x)^3 ≤ a*x*x := by
  have hz := ((hu.sub hc).mul (oneH.sub hx)).add (hr.mul hx)
  rw [pow_succ,sq]
  exact ((hz.mul hz).mul hz).le ((ha.mul hx).mul hx) h

theorem angle_boxes {x : ℝ} (hx : x ∈ Icc (0.01:ℝ) 0.5) :
    (over x*(1-x)+3*x)^2 ≤ 8*x ∧
    ((over x-0)*(1-x)+4.829*x)^3 ≤ 108*x*x ∧
    ((over x-0.1)*(1-x)+4.310*x)^3 ≤ 72*x*x ∧
    ((over x-0.18)*(1-x)+4*x)^3 ≤ 54*x*x := by
  have hx' : (bounds 10 500).Holds x := bounds_holds (by norm_num at hx ⊢; exact hx)
  obtain ⟨Y,hy,h⟩ := certified test_pass hx'
  simp only [testBoth,Bool.and_eq_true] at h
  have hu := upper_sound hy
  refine ⟨?_,?_,?_,?_⟩
  · have h₃ : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
    have h₈ : (q 8000).Holds 8 := by convert holds_q 8000 using 1; norm_num
    have hz := (hu.mul (oneH.sub hy)).add (h₃.mul hy)
    rw [sq]; exact (hz.mul hz).le (h₈.mul hy) h.1.1.1
  · exact at_sound h.1.1.2 hy hu (by convert holds_q 4829 using 1; norm_num)
      (by convert holds_q 0 using 1; norm_num)
      (by convert holds_q 108000 using 1; norm_num)
  · exact at_sound h.1.2 hy hu (by convert holds_q 4310 using 1; norm_num)
      (by convert holds_q 100 using 1; norm_num)
      (by convert holds_q 72000 using 1; norm_num)
  · exact at_sound h.2 hy hu (by convert holds_q 4000 using 1; norm_num)
      (by convert holds_q 180 using 1; norm_num)
      (by convert holds_q 54000 using 1; norm_num)

end JointEntropy.Grid.Pent
