import JointEntropy.CrossCheckReal

/-! Rational certificate for four.md §2. On 0.01 ≤ q ≤ 0.625
we square the radical comparison for both endpoint lengths.
All subdivision and comparisons are checked by the kernel. -/
namespace JointEntropy.Grid.Quart
open Set JointEntropy.Cert JointEntropy.Cross
open JointEntropy.Cross.Check (omegaI omega_sound)

private def testAt (X U R C : I) : Bool :=
  let a := (U-C)*(q 1000-X)+(q 2000+R)*X
  (a*a).le (q 8000*R*X)

private def testBoth (X : I) : Bool :=
  let u := omegaI X
  testAt X u (q 1250) (q 0) && testAt X u (q 1000) (q 70)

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

private theorem at_sound {X U R C : I} {x u r c : ℝ} (h : testAt X U R C = true)
    (hx : X.Holds x) (hu : U.Holds u) (hr : R.Holds r) (hc : C.Holds c) :
    ((u-c)*(1-x)+(2+r)*x)^2 ≤ 8*r*x := by
  have h₁ : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have h₂ : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have h₈ : (q 8000).Holds 8 := by convert holds_q 8000 using 1; norm_num
  have ha := ((hu.sub hc).mul (h₁.sub hx)).add ((h₂.add hr).mul hx)
  rw [sq]
  exact (ha.mul ha).le ((h₈.mul hr).mul hx) h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem test_pass : testTree 8 (bounds 10 625) = true := by decide +kernel

theorem angle_box {r c x : ℝ} (hp : (r = 1.25 ∧ c = 0) ∨ (r = 1 ∧ c = 0.07))
    (hx : x ∈ Icc (0.01:ℝ) 0.625) :
    ((upper x-c)*(1-x)+(2+r)*x)^2 ≤ 8*r*x := by
  have hx' : (bounds 10 625).Holds x := bounds_holds (by norm_num at hx ⊢; exact hx)
  obtain ⟨Y, hy, h⟩ := certified test_pass hx'
  rw [testBoth, Bool.and_eq_true] at h
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact at_sound h.1 hy (omega_sound hy)
      (by convert holds_q 1250 using 1; norm_num) (by convert holds_q 0 using 1; norm_num)
  · exact at_sound h.2 hy (omega_sound hy)
      (by convert holds_q 1000 using 1; norm_num) (by convert holds_q 70 using 1; norm_num)

end JointEntropy.Grid.Quart
