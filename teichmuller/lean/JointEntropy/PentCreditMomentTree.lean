import JointEntropy.PentCreditMomentPower
import JointEntropy.PentCreditAngleArea

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
open JointEntropy.Cert
inductive Moment where
  | mass
  | share
  | square
def integrand (p : ℝ) (k : Moment) (t : ℝ) : ℝ := match k with
  | .mass => (1+t^(p-3))/(1+t^p)^gamma p
  | .share => (1+t^(p-2))/(1+t^p)
  | .square => t/(1+1.1*t^p)^gamma p
theorem integrand_ii (r : Range p) (k : Moment) {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u) :
    IntervalIntegrable (integrand p k) volume l u := by
  have hp := zero_lt_one.trans r.one
  have hp2 : 0 < p-2 := by linarith only [r.lo]
  have hp3 : 0 < p-3 := by linarith only [r.lo]
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hu]
  intro x hx
  have hn := hl.trans hx.1
  apply ContinuousAt.continuousWithinAt
  cases k <;> unfold integrand <;> dsimp only <;> fun_prop (disch := first | positivity | exact Or.inr hp.le | exact Or.inr hp2.le | exact Or.inr hp3.le | exact Or.inr (gamma_pos r.one).le)
structure MomHint where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
def pointI (l u : ℕ) (k : Moment) (h : MomHint) :=
  let x := enclosure l u true
  let y := enclosure h.a h.b (lowCheck h.a l && highCheck u h.b)
  let z := y * (x*x*x)
  match k with
  | .mass => (q 1000+y)/gammaI (q 1000+z) h.c h.d
  | .share => (q 1000+y*x)/(q 1000+z)
  | .square => x/gammaI (q 1000+q 1100*z) h.c h.d
theorem point_ok (r : Range p) {l u : ℕ} (k : Moment) (h : MomHint)
    (ht : t ∈ Icc (val l) (val u)) : (pointI l u k h).Holds (integrand p k t) := by
  have hx := enc_ok (ok := true) (fun _ => ht)
  have hn := (val_nn l).trans ht.1
  have h3 : 0 < p-3 := by linarith only [r.lo]
  have hy : (enclosure h.a h.b (lowCheck h.a l && highCheck u h.b)).Holds (t^(p-3)) := by
    apply enc_ok; intro he; simp only [Bool.and_eq_true] at he
    exact ⟨(low_ok r he.1).trans (Real.rpow_le_rpow (val_nn _) ht.1 h3.le),
      (Real.rpow_le_rpow hn ht.2 h3.le).trans (high_ok r he.2)⟩
  have he : t^(p-3)*(t*t*t) = t^p := by
    rw [show t*t*t=t^3 by ring,← Real.rpow_natCast,← Real.rpow_add_of_nonneg hn h3.le (by positivity),show p-3+((3:ℕ):ℝ) = p by norm_num]
  have hz := hy.mul ((hx.mul hx).mul hx)
  rw [he] at hz
  cases k
  · exact (c1000.add hy).div (gammaI_ok r (c1000.add hz) (le_add_of_nonneg_right (by positivity)) _ _)
  · have ht2 : t^(p-3)*t = t^(p-2) := by
      rw [show p-2 = (p-3)+1 by ring,Real.rpow_add_of_nonneg hn h3.le zero_le_one,Real.rpow_one]
    have h2 := hy.mul hx; rw [ht2] at h2
    exact (c1000.add h2).div (c1000.add hz)
  · have h11 : (q 1100).Holds (1.1:ℝ) := by convert holds_q 1100 using 1; norm_num
    exact hx.div (gammaI_ok r (c1000.add (h11.mul hz)) (le_add_of_nonneg_right (by positivity)) _ _)
def piece (p : ℝ) (k : Moment) (l u : ℕ) := ∫ t in val l..val u, integrand p k t
theorem val_le {l u : ℕ} (h : l ≤ u) : val l ≤ val u :=
  div_le_div_of_nonneg_right (by exact_mod_cast h : (l:ℝ) ≤ u) (by positivity)
theorem piece_ok (r : Range p) {l u : ℕ} (k : Moment) (h : MomHint) (hl : l ≤ u) :
    ((pt u-pt l)*pointI l u k h).Holds (piece p k l u) := by
  let s := pointI l u k h
  intro he
  have ho : s.ok = true := (Bool.and_eq_true _ _ |>.mp (show ((pt u-pt l).ok && s.ok) = true from he)).2
  have hi := integrand_ii r k (val_nn l) (val_le hl)
  have h1 := intervalIntegral.integral_mono_on (val_le hl) (intervalIntegrable_const (c := v s.lo)) hi
    (fun x hx => (point_ok r k h hx ho).1)
  have h2 := intervalIntegral.integral_mono_on (val_le hl) hi (intervalIntegrable_const (c := v s.hi))
    (fun x hx => (point_ok r k h hx ho).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h1 h2
  have hn := point_ok r k h (show val l ∈ Icc (val l) (val u) from ⟨le_rfl,val_le hl⟩) ho
  have hlo : s.Holds (v s.lo) := fun _ => ⟨le_rfl,hn.1.trans hn.2⟩
  have hhi : s.Holds (v s.hi) := fun _ => ⟨hn.1.trans hn.2,le_rfl⟩
  have hw := (pt_ok u).sub (pt_ok l)
  exact ⟨(hw.mul hlo he).1.trans h1,h2.trans (hw.mul hhi he).2⟩
inductive MTree where
  | tip (h : MomHint)
  | pair (a b : MTree)
def MTree.eval (k : Moment) (l u : ℕ) : MTree → I
  | .tip h => (pt u-pt l)*pointI l u k h
  | .pair a b => a.eval k l ((l+u)/2) + b.eval k ((l+u)/2) u
theorem MTree.sound (r : Range p) {l u : ℕ} (k : Moment) (t : MTree) (hl : l ≤ u) :
    (t.eval k l u).Holds (piece p k l u) := by
  induction t generalizing l u with
  | tip h => exact piece_ok r k h hl
  | pair a b ha hb =>
    have hl1 : l ≤ (l+u)/2 := by omega
    have hl2 : (l+u)/2 ≤ u := by omega
    have hh := (ha hl1).add (hb hl2)
    unfold piece at *
    rw [intervalIntegral.integral_add_adjacent_intervals (integrand_ii r k (val_nn _) (val_le hl1))
      (integrand_ii r k (val_nn _) (val_le hl2))] at hh
    exact hh
def Checked (k : Moment) (l u a b : ℕ) : Prop := l ≤ u ∧ ∀ {p : ℝ}, Range p → piece p k l u ∈ Icc (val a) (val b)
theorem Checked.leaf {k : Moment} {l u a b : ℕ} (t : MTree) (hl : l ≤ u)
    (h : ((pt a).le (t.eval k l u) && (t.eval k l u).le (pt b)) = true) : Checked k l u a b := by
  simp only [Bool.and_eq_true] at h
  exact ⟨hl,fun r => ⟨(pt_ok a).le (t.sound r k hl) h.1,(t.sound r k hl).le (pt_ok b) h.2⟩⟩
theorem Checked.join {k : Moment} {l m u a b c d : ℕ} (h : Checked k l m a b)
    (i : Checked k m u c d) : Checked k l u (a+c) (b+d) := by
  refine ⟨h.1.trans i.1,?_⟩
  intro p r
  have hv (x y : ℕ) : val (x+y) = val x + val y := by rw [val,val,val,Nat.cast_add,add_div]
  have he : piece p k l m + piece p k m u = piece p k l u :=
    intervalIntegral.integral_add_adjacent_intervals (integrand_ii r k (val_nn _) (val_le h.1)) (integrand_ii r k (val_nn _) (val_le i.1))
  rw [hv,hv,← he]
  exact ⟨add_le_add (h.2 r).1 (i.2 r).1,add_le_add (h.2 r).2 (i.2 r).2⟩
end JointEntropy.PentCredit
