import JointEntropy.HexEvalSlab
import JointEntropy.HexEvalTest
import JointEntropy.NineCheckEnv

/-! Check rounded K and W against a single tangent at the anchor x.
The only variable logarithm is log (1-1/x); its hint is verified by
the interval kernel. All log 2 factors use the shared enclosure. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo logTwo_holds)

def tangent (x k K W h : I) : Bool :=
  let one := q 1000
  let two := q 2000
  let l := (one-one/x).log h+two*logTwo/x
  let K₀ := ((-two)*logTwo/x).exp*(x+(one+two*logTwo/x)*(k-x))
  let W₀ := (x-one)*l+(l+one/x-two*logTwo*(x-one)/(x*x))*(k-x)
  K.le K₀ && W₀.le W

def finish (K W : I) : Bool :=
  let c := q 2000*logTwo
  K.le (q 12000-c) && (c-q 1000).le W

private theorem one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem twelve : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num

private theorem node_mono {g D S k K W K' W' : ℝ} (hg : 0 < g) (hD : 0 < D)
    (hK : K ≤ K') (hW : W' ≤ W) (hn : Node g D S k K W) :
    Node g D S k K' W' := by
  intro s n m h hm
  refine le_trans ?_ (hn s h hm)
  have hb := s.hb.1
  have hc : 0 ≤ g+(1+g)*D*s.b := by positivity
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK hc) (Real.exp_pos s.ξ).le
  have hw := mul_le_mul_of_nonneg_left hW (by norm_num [F] : 0 ≤ F)
  unfold raw
  linarith only [hk,hw]

theorem node_tangent {g D S x k K W : ℝ} {X Y A B h : I} (hg : 0 < g) (hD : 0 < D)
    (hx : X.Holds x) (hk : Y.Holds k) (ha : A.Holds K) (hb : B.Holds W)
    (hc : tangent X Y A B h = true) (hn : Node g D S k K W) :
    Node g D S k (stretch x k) (shear x k) := by
  simp only [tangent, Bool.and_eq_true] at hc
  have hr := (two.mul logTwo_holds).div hx
  have hl := ((one.sub (one.div hx)).log h).add hr
  have hK := ((two.neg.mul logTwo_holds).div hx).exp.mul
    (hx.add ((one.add hr).mul (hk.sub hx)))
  have hW := ((hx.sub one).mul hl).add
    (((hl.add (one.div hx)).sub (((two.mul logTwo_holds).mul
      (hx.sub one)).div (hx.mul hx))).mul (hk.sub hx))
  exact node_mono hg hD (ha.le hK hc.1) (hW.le hb hc.2) hn

theorem node_finish {g D S K W : ℝ} {A B : I} (hg : 0 < g) (hD : 0 < D)
    (ha : A.Holds K) (hb : B.Holds W) (hc : finish A B = true) (hn : Node g D S 12 K W) :
    Node g D S 12 (12-2*Real.log 2) (2*Real.log 2-1) := by
  simp only [finish, Bool.and_eq_true] at hc
  have ht := two.mul logTwo_holds
  exact node_mono hg hD (ha.le (twelve.sub ht) hc.1) ((ht.sub one).le hb hc.2) hn

end JointEntropy.Hex.Eval.Check
