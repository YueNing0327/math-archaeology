import JointEntropy.CrossCheckReal
import JointEntropy.RectThreshold
open Set Teichmuller JointEntropy.Cert
namespace JointEntropy.PentLower
private def testBoth (X : I) : Bool :=
  let t := q 1000-X
  let s := t*t
  let w := s*s
  let H := (q 900*t/X)*(q 1000-w*w*s)
  let a := H+q 5000
  let b := H+q 3000
  (a*a*(a*a)*X).le (q 1024000) && (b*b*b*X).le (q 54000)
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
set_option maxHeartbeats 2000000 in
private theorem test_pass : testTree 12 (bounds 160 1000) = true := by decide +kernel

theorem long_bound {x : ℝ} (hx : x ∈ Icc (0.16:ℝ) 1) :
    (heightFactor 10 x+5)^4*x ≤ 1024 ∧ (heightFactor 10 x+3)^3*x ≤ 54 := by
  have hx' : (bounds 160 1000).Holds x := bounds_holds (by norm_num at hx ⊢;exact hx)
  obtain ⟨Y,hy,h⟩ := certified test_pass hx'
  have h1 : (q 1000).Holds 1 := by convert holds_q 1000 using 1;norm_num
  have h3 : (q 3000).Holds 3 := by convert holds_q 3000 using 1;norm_num
  have h5 : (q 5000).Holds 5 := by convert holds_q 5000 using 1;norm_num
  have h9 : (q 900).Holds 0.9 := by convert holds_q 900 using 1;norm_num
  have hA : (q 1024000).Holds 1024 := by convert holds_q 1024000 using 1;norm_num
  have hB : (q 54000).Holds 54 := by convert holds_q 54000 using 1;norm_num
  have ht := h1.sub hy
  have hs := ht.mul ht
  have hw := hs.mul hs
  have hh := ((h9.mul ht).div hy).mul (h1.sub ((hw.mul hw).mul hs))
  have he : 0.9*(1-x)/x*(1-((1-x)*(1-x)*((1-x)*(1-x))*
      ((1-x)*(1-x)*((1-x)*(1-x)))*((1-x)*(1-x)))) = heightFactor 10 x := by
    rw [heightFactor,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast,Nat.cast_ofNat];ring
  rw [he] at hh
  have a := hh.add h5
  have b := hh.add h3
  rw [testBoth,Bool.and_eq_true] at h
  constructor
  · convert (((a.mul a).mul (a.mul a)).mul hy).le hA h.1 using 1;ring
  · convert (((b.mul b).mul b).mul hy).le hB h.2 using 1;ring

end JointEntropy.PentLower
