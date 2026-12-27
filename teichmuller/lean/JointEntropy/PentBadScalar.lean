import JointEntropy.PentNormalRateCore

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {opp : Bool}

variable {r L b t : ℝ}
open JointEntropy.Cert JointEntropy.Cross.Check
def omegaUp (v : ℝ) := 0.895*(1-(1-v)^10/(1-0.589*v))
private def test (X : I) : Bool :=
  let t := q 1000-X
  let s := t*t
  let u := s*s
  let H := q 895*(q 1000-u*u*s/(q 1000-q 589*X))
  (H-X).le (q 590) && ((H-(q 3386-q 4000*X/H)*X).le (q 325) ||
    (H-(q 2000-X/H)*X).le (q 325))
private def tree : ℕ → I → Bool
  | 0, X => test X
  | n+1, X => if test X then true else tree n X.left && tree n X.right

private theorem leaf {n : ℕ} {X : I} {v : ℝ} (h : tree n X = true) (hv : X.Holds v) :
    ∃ Y, Y.Holds v ∧ test Y = true := by
  induction n generalizing X with
  | zero => exact ⟨X,hv,h⟩
  | succ n ih =>
    rw [tree] at h
    split at h
    · exact ⟨X,hv,by assumption⟩
    rw [Bool.and_eq_true] at h
    exact hv.split.elim (ih h.1) (ih h.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : tree 14 (bounds 30 1000) = true := by decide +kernel

theorem cap_box {v : ℝ} (hv : v ∈ Icc (0.03:ℝ) 1) :
    omegaUp v-v ≤ 0.59 ∧ (omegaUp v-(3.386-4*v/omegaUp v)*v ≤ 0.325 ∨
      omegaUp v-(2-v/omegaUp v)*v ≤ 0.325) := by
  have hh : (bounds 30 1000).Holds v := bounds_holds (by norm_num at hv ⊢;exact hv)
  obtain ⟨Y,hy,h⟩ := leaf checked hh
  have h1000 : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have h895 : (q 895).Holds 0.895 := by convert holds_q 895 using 1; norm_num
  have h589 : (q 589).Holds 0.589 := by convert holds_q 589 using 1; norm_num
  have h590 : (q 590).Holds 0.59 := by convert holds_q 590 using 1; norm_num
  have h3386 : (q 3386).Holds 3.386 := by convert holds_q 3386 using 1; norm_num
  have h4000 : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
  have h2000 : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have h325 : (q 325).Holds 0.325 := by convert holds_q 325 using 1; norm_num
  have ht := h1000.sub hy
  have hs := ht.mul ht
  have hu := hs.mul hs
  have hw := h895.mul (h1000.sub (((hu.mul hu).mul hs).div (h1000.sub (h589.mul hy))))
  rw [show (1-v)*(1-v)*((1-v)*(1-v))*((1-v)*(1-v)*((1-v)*(1-v)))*((1-v)*(1-v)) = (1-v)^10 by ring] at hw
  rw [test,Bool.and_eq_true,Bool.or_eq_true] at h
  refine ⟨(hw.sub hy).le h590 h.1,?_⟩
  exact h.2.imp (fun a => (hw.sub ((h3386.sub ((h4000.mul hy).div hw)).mul hy)).le h325 a)
    (fun a => (hw.sub ((h2000.sub (hy.div hw)).mul hy)).le h325 a)

end JointEntropy.Grid.PentProjection
