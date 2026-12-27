import JointEntropy.TenTariff
import JointEntropy.IntervalExp

/-!
# Six-dimensional rectangular comparisons

The narrow branch is W(v)=5*((4/v)^(1/5)-1)-1. In the coordinate
u=log(2/v) its slope is root v. The second tangent must be taken
at .111257, not .111256: the latter is still too steep at .111255.
All proposed logarithm enclosures below are checked by I.log.
-/
noncomputable section
namespace JointEntropy.Hex
open JointEntropy.Cert

def root (v : ℝ) := (4/v)^(1/(5:ℝ))
def W (v : ℝ) := 5*(root v-1)-1

private def micro (n : ℤ) : I := ⟨n*10^36,n*10^36,true⟩

private theorem micro_holds (n : ℤ) : (micro n).Holds ((n:ℝ)/1000000) := by
  intro _
  simp only [micro, Cert.v, S]
  push_cast
  constructor <;> apply le_of_eq <;> ring

private def guess (n : ℤ) : I := ⟨(n-1)*10^29,(n+1)*10^29,true⟩

private theorem one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem four : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
private theorem five : (q 5000).Holds 5 := by convert holds_q 5000 using 1; norm_num

private def rootI (x : I) (r : ℤ) := (q 4000/x).pow (q 1000/q 5000) (guess r)
private def costI (r : I) := q 5000*(r-q 1000)-q 1000

private def gradI (p x : I) (l : ℤ) :=
  let e := q 1000
  (e-e/p)*(e-(e+p*x)*(e-x).pow p (guess l))/x

private def heightI (p x : I) (l : ℤ) :=
  let e := q 1000
  (e-e/p)*(e-x)/x*(e-(e-x).pow p (guess l))

variable {p x : ℝ} {P X R : I}

private theorem root_holds (hx : X.Holds x) (r : ℤ) :
    (rootI X r).Holds (root x) :=
  (four.div hx).pow (one.div five) (guess r)

private theorem cost_holds (hr : R.Holds (root x)) : (costI R).Holds (W x) :=
  (five.mul (hr.sub one)).sub one

private theorem grad_holds (hp : P.Holds p) (hx : X.Holds x) (l : ℤ) :
    (gradI P X l).Holds (Ten.grad p x) :=
  ((one.sub (one.div hp)).mul
    (one.sub ((one.add (hp.mul hx)).mul ((one.sub hx).pow hp (guess l))))).div hx

private theorem height_holds (hp : P.Holds p) (hx : X.Holds x) (l : ℤ) :
    (heightI P X l).Holds (heightFactor p x) :=
  (((one.sub (one.div hp)).mul (one.sub hx)).div hx).mul
    (one.sub ((one.sub hx).pow hp (guess l)))

private theorem lower : (micro 7916330).Holds 7.91633 := by
  convert micro_holds 7916330 using 1
  norm_num

private theorem upper : (micro 7916331).Holds 7.916331 := by
  convert micro_holds 7916331 using 1
  norm_num

private theorem width0 : (micro 111255).Holds 0.111255 := by
  convert micro_holds 111255 using 1
  norm_num

private theorem rt0 : (rootI (micro 111255) 35822247762454).Holds (root 0.111255) :=
  root_holds width0 _

private theorem width1 : (micro 111256).Holds 0.111256 := by
  convert micro_holds 111256 using 1
  norm_num

private theorem rt1 : (rootI (micro 111256) 35822157879257).Holds (root 0.111256) :=
  root_holds width1 _

private theorem width2 : (micro 111257).Holds 0.111257 := by
  convert micro_holds 111257 using 1
  norm_num

private theorem rt2 : (rootI (micro 111257) 35822067996868).Holds (root 0.111257) :=
  root_holds width2 _

private theorem g₀ :
    (gradI (micro 7916330) (micro 111255) (-1179449237596)).Holds
      (Ten.grad 7.91633 0.111255) :=
  grad_holds lower width0 _

private theorem h₀ :
    (heightI (micro 7916330) (micro 111255) (-1179449237596)).Holds
      (heightFactor 7.91633 0.111255) :=
  height_holds lower width0 _

theorem left_slope : Ten.grad 7.91633 0.111255 ≤ root 0.111255 :=
  g₀.le rt0 (by decide +kernel)

theorem left_value : heightFactor 7.91633 0.111255 ≤ W 0.111255 :=
  h₀.le (cost_holds rt0) (by decide +kernel)

/-- This candidate brackets the contact in the same-variable test, but
its slope exceeds the derivative of the *fixed* supporting line. -/
theorem near_slope :
    Ten.grad 7.91633 0.111255 < root 0.111256 ∧
      root 0.111256 < Ten.grad 7.91633 0.111256 :=
  ⟨g₀.lt rt1 (by decide +kernel),
    rt1.lt (grad_holds lower width1 (-1179460489423)) (by decide +kernel)⟩

theorem near_value : heightFactor 7.91633 0.111256 < W 0.111256 :=
  (height_holds lower width1 (-1179460489423)).lt (cost_holds rt1) (by decide +kernel)

theorem right_slope : root 0.111257 ≤ Ten.grad 7.91633 0.111255 :=
  rt2.le g₀ (by decide +kernel)

theorem right_value :
    heightFactor 7.91633 0.111255 ≤ W 0.111257+root 0.111257*Real.log (0.111257/0.111255) :=
  h₀.le ((cost_holds rt2).add
    (rt2.mul ((width2.div width0).log (guess 179765586)))) (by decide +kernel)

theorem small_slope : Ten.grad 7.916331 0.111255 ≤ 1+1.04715 := by
  have hk : (micro 1047150).Holds 1.04715 := by
    convert micro_holds 1047150 using 1
    norm_num
  exact (grad_holds upper width0 (-1179449237596)).le (one.add hk) (by decide +kernel)

theorem small_cut : 4/(1+1.04715)^5 ≤ (0.111255:ℝ) := by norm_num

theorem upper_witness : W 0.111255 < heightFactor 7.916331 0.111255 :=
  (cost_holds rt0).lt (height_holds upper width0 (-1179449237596)) (by decide +kernel)

end JointEntropy.Hex

namespace Teichmuller
open JointEntropy

theorem six_upper : R 6 < 7.916331 := by
  have hcut : (2:ℝ)^(2-((6:ℝ)-1)) = 1/8 := by
    rw [show (2:ℝ)-(6-1) = -((3:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hc : rectCap 6 0.111255 = Hex.W 0.111255 := by
    unfold rectCap
    dsimp only
    rw [Nat.cast_ofNat, hcut, ite_eq_left (by norm_num : (0.111255:ℝ) ≤ 1/8),
      show (6:ℝ)-1 = 5 by norm_num]
    rfl
  by_contra! h
  have ht := ((rect_iff (by norm_num : 3 ≤ 6) (by norm_num : (1:ℝ) ≤ 7.916331)).mpr h).2
    0.111255 (by norm_num)
  exact Hex.upper_witness.not_ge (ht.trans_eq hc)

end Teichmuller

