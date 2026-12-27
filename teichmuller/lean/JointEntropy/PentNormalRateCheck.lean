import JointEntropy.CrossCheckReal
open Set JointEntropy.Cert JointEntropy.Cross.Check
namespace JointEntropy.Grid.PentProjection
noncomputable def barrier (x : ℝ) := (max (max (max (max (1693/1000-2*x) (2386/1000-4*x)) (3079/1000-8*x)) (3772/1000-16*x)) (4465/1000-32*x))
private def barI (X : I) := (mx (mx (mx (mx ((q 1693)-(q 2000)*X) ((q 2386)-(q 4000)*X)) ((q 3079)-(q 8000)*X)) ((q 3772)-(q 16000)*X)) ((q 4465)-(q 32000)*X))
private theorem bar_sound {X : I} {x : ℝ} (h : X.Holds x) : (barI X).Holds (barrier x) := by
  have h1 : ((q 1693)-(q 2000)*X).Holds (1693/1000-2*x) := by
    convert (holds_q 1693).sub ((holds_q 2000).mul h) using 1;ring
  have h2 : ((q 2386)-(q 4000)*X).Holds (2386/1000-4*x) := by
    convert (holds_q 2386).sub ((holds_q 4000).mul h) using 1;ring
  have h3 : ((q 3079)-(q 8000)*X).Holds (3079/1000-8*x) := by
    convert (holds_q 3079).sub ((holds_q 8000).mul h) using 1;ring
  have h4 : ((q 3772)-(q 16000)*X).Holds (3772/1000-16*x) := by
    convert (holds_q 3772).sub ((holds_q 16000).mul h) using 1;ring
  have h5 : ((q 4465)-(q 32000)*X).Holds (4465/1000-32*x) := by
    convert (holds_q 4465).sub ((holds_q 32000).mul h) using 1;ring
  exact (mx_sound (mx_sound (mx_sound (mx_sound h1 h2) h3) h4) h5)
noncomputable def tenthRate (x : ℝ) := 0.36*(0.895*(1-(1-x)^10))
noncomputable def halfRate (x : ℝ) := 0.36*(0.895*(1-2*(1-x)^10/(2-x)))
private def testBoth (X : I) : Bool :=
  let t := q 1000-X
  let s := t*t
  let w := s*s
  let v := w*w*s
  let H := q 360*(q 895*(q 1000-v))
  let G := q 360*(q 895*(q 1000-q 2000*v/(q 2000-X)))
  let K := q 936-G
  ((q 310*X+t*H).le (barI X*X)) && ((G*G).le (K*K*X))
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
private theorem rates_ok : testTree 13 (bounds 20 500) = true := by decide +kernel
theorem rate_box (x : ℝ) (hx : x ∈ Icc (0.02:ℝ) 0.5) :
    0.31*x+(1-x)*tenthRate x ≤ barrier x*x ∧
    halfRate x*halfRate x ≤ (0.936-halfRate x)*(0.936-halfRate x)*x := by
  have hx' : (bounds 20 500).Holds x := bounds_holds (by norm_num at hx ⊢;exact hx)
  obtain ⟨Y,hy,h⟩ := certified rates_ok hx'
  have h1000 : (q 1000).Holds 1 := by convert holds_q 1000 using 1;norm_num
  have h2000 : (q 2000).Holds 2 := by convert holds_q 2000 using 1;norm_num
  have h360 : (q 360).Holds 0.36 := by convert holds_q 360 using 1;norm_num
  have h895 : (q 895).Holds 0.895 := by convert holds_q 895 using 1;norm_num
  have h936 : (q 936).Holds 0.936 := by convert holds_q 936 using 1;norm_num
  have h310 : (q 310).Holds 0.31 := by convert holds_q 310 using 1;norm_num
  have ht := h1000.sub hy
  have hs := ht.mul ht
  have hw := hs.mul hs
  have hv := (hw.mul hw).mul hs
  have ht10 := h360.mul (h895.mul (h1000.sub hv))
  have ht95 := h360.mul (h895.mul (h1000.sub ((h2000.mul hv).div (h2000.sub hy))))
  have e : (1-x)*(1-x)*((1-x)*(1-x))*((1-x)*(1-x)*((1-x)*(1-x)))*((1-x)*(1-x)) = (1-x)^10 := by ring
  rw [e] at ht10 ht95
  have hK := h936.sub ht95
  rw [testBoth,Bool.and_eq_true] at h
  exact ⟨((h310.mul hy).add (ht.mul ht10)).le ((bar_sound hy).mul hy) h.1,
    (ht95.mul ht95).le ((hK.mul hK).mul hy) h.2⟩

end JointEntropy.Grid.PentProjection
