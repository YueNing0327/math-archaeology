import JointEntropy.PentZeroDefs
import JointEntropy.PentZeroLine

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

open JointEntropy.Cert
def val (k : ℕ) : ℝ := (k:ℝ)/10^12
theorem point (k : ℕ) : (pt k).Holds (val k) := by
  intro _; simp only [pt,JointEntropy.Cert.v,JointEntropy.Cert.S,val,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat]
  constructor <;> apply le_of_eq <;> ring
theorem c0 : (q 0).Holds 0 := by convert holds_q 0 using 1; norm_num
theorem c589 : (q 589).Holds 0.589 := by convert holds_q 589 using 1; norm_num
theorem c600 : (q 600).Holds 0.6 := by convert holds_q 600 using 1; norm_num
theorem c895 : (q 895).Holds 0.895 := by convert holds_q 895 using 1; norm_num
theorem c1000 : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
theorem c3000 : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
theorem c4000 : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num

def Root (z a u : ℝ) := u+0.6*a*(3*z-z*z*z*u)
def LogCut (z j a M u : ℝ) := u+0.6*a*(1+j-z*u/M)
theorem hsupp {G A U : I} (hg : G.Holds z) (ha : A.Holds a) (hu : U.Holds u) :
    (support G A U).Holds (Root z a u) :=
  hu.add ((c600.mul ha).mul ((c3000.mul hg).sub (((hg.mul hg).mul hg).mul hu)))
theorem hlog {G J A M U : I} (hg : G.Holds z) (hj : J.Holds w) (ha : A.Holds a) (hm : M.Holds L)
    (hu : U.Holds u) : (costLog G J A M U).Holds (LogCut z w a L u) :=
  hu.add ((c600.mul ha).mul ((c1000.add hj).sub ((hg.mul hu).div hm)))
theorem hline {W F A X N U : I} (hw : W.Holds w) (hd : F.Holds D) (ha : A.Holds a)
    (hx : X.Holds x) (hn : N.Holds y) (hu : U.Holds u) : (tangentI W F A X N U).Holds (line w D a x y u) :=
  (((c1000.sub hu).mul hw).add (((c3000.sub hd).mul hu))).add ((hu.sub ha).mul hn) |>.add
    ((hx.sub hu).mul (c1000.sub (ha.div hx)))
theorem hup {B : I} (hb : B.Holds b) : (upperI B).Holds (omegaUp b) := by
  have hh := c1000.sub hb
  have hs := hh.mul hh
  have hu := hs.mul hs
  have he := c895.mul (c1000.sub (((hu.mul hu).mul hs).div (c1000.sub (c589.mul hb))))
  rw [show (1-b)*(1-b)*((1-b)*(1-b))*((1-b)*(1-b)*((1-b)*(1-b)))*((1-b)*(1-b)) = (1-b)^10 by ring] at he
  exact he

def insideBox (B : Box) (L v : ℝ) := L ∈ Icc (val B.l) (val B.h) ∧ v ∈ Icc (val B.a) (val B.b)
theorem val_nn (k : ℕ) : 0 ≤ val k := by unfold val; positivity

def safe : Tree → Bool
  | .cell .. => true
  | .up i a b => decide (i ≤ 10^12) && (safe a && safe b)
  | .left _ a b => safe a && safe b
theorem find_cell {m : Band} {B : Box} {tree : Tree} (hc : verify m B tree = true)
    (hs : safe tree = true) (hl : insideBox B L v) (hb : val B.b ≤ 1) : ∃ (Y : Box) (d x n g j : ℕ), insideBox Y L v ∧ val Y.b ≤ 1 ∧
      check m Y d x n g j = true := by

  induction tree generalizing B with
  | cell d x n g j => exact ⟨B,d,x,n,g,j,hl,hb,hc⟩
  | left i _ _ h₁ h₂ =>
    rw [verify,Bool.and_eq_true] at hc
    rw [safe,Bool.and_eq_true] at hs
    rcases le_total L (val i) with h|h
    · exact h₁ hc.1 hs.1 ⟨⟨hl.1.1,h⟩,hl.2⟩ hb
    exact h₂ hc.2 hs.2 ⟨⟨h,hl.1.2⟩,hl.2⟩ hb
  | up i _ _ h₁ h₂ =>
    rw [verify,Bool.and_eq_true] at hc
    simp only [safe,Bool.and_eq_true,decide_eq_true_eq] at hs
    have hi : val i ≤ 1 := by rw [val,div_le_one (by norm_num)];exact_mod_cast hs.1
    rcases le_total v (val i) with h|h
    · exact h₁ hc.1 hs.2.1 ⟨hl.1,hl.2.1,h⟩ hi
    exact h₂ hc.2 hs.2.2 ⟨hl.1,h,hl.2.2⟩ hb

end JointEntropy.Grid.PentProjection.Zero
