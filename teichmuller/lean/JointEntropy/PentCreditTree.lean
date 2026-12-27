import JointEntropy.PentCreditBounds

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Cert
structure Box where
  l : I
  u : I
  a : I
  b : I
  strong : Bool
  tall : Bool
def Box.low (s : Box) := {s with u := (s.l+s.u)/q 2000}
def Box.high (s : Box) := {s with l := (s.l+s.u)/q 2000}
def Box.left (s : Box) := {s with b := (s.a+s.b)/q 2000}
def Box.right (s : Box) := {s with a := (s.a+s.b)/q 2000}
def Box.test (s : Box) (h : Leaf) :=
  let z := qi s.l s.a
  let j := qi (s.l/s.b) (q 1000/s.b)
  let v := if s.tall then z else s.u*pi s.l s.a/q 873
  rowsTest (s.l/q 894) (q 32*s.a) j z v s.strong h
inductive Tree where
  | leaf (h : Leaf)
  | height (x y : Tree)
  | width (x y : Tree)
def Tree.check (s : Box) : Tree → Bool
  | .leaf h => s.test h
  | .height x y => !s.tall && x.check s.low && y.check s.high
  | .width x y => x.check s.left && y.check s.right
def Covered (s : Box) : Prop := ∃ t : Tree, t.check s = true
variable {s : Box}
theorem Covered.height (ht : s.tall = false) (hx : Covered s.low) (hy : Covered s.high) : Covered s := by
  obtain ⟨x,hx⟩ := hx; obtain ⟨y,hy⟩ := hy
  exact ⟨.height x y,by simp [Tree.check,ht,hx,hy]⟩
theorem Covered.width (hx : Covered s.left) (hy : Covered s.right) : Covered s := by
  obtain ⟨x,hx⟩ := hx; obtain ⟨y,hy⟩ := hy
  exact ⟨.width x y,by simp [Tree.check,hx,hy]⟩
variable {h w q₀ j u γ β B : ℝ}
structure InBox (s : Box) (h w u : ℝ) where
  l : ℝ
  top : ℝ
  a : ℝ
  b : ℝ
  hl : s.l.Holds l
  ht : s.u.Holds top
  ha : s.a.Holds a
  hb : s.b.Holds b
  lp : 0 < l
  an : 0 ≤ a
  lower : l ≤ h
  upper : s.tall = false → h ≤ top
  left : a ≤ w
  right : w ≤ b
  strong : 0.79 ≤ u → s.strong = true

theorem Box.sound (e : Envelope h w q₀ j u γ) (c : Choice u β B) (i : InBox s h w u)
    {leaf : Leaf} (ht : s.test leaf = true) : Paid γ h w q₀ j β B := by
  rcases le_or_gt (q₀*B) (0.032*w*j) with hA|hA
  · exact .inl hA
  have hg : 0 < γ := by linarith only [e.exponent.1]
  have r : Rate γ (i.l/0.894) (0.032*i.a) := ⟨⟨hg,by linarith only [e.exponent.2]⟩,
    div_pos i.lp (by norm_num),mul_nonneg (by norm_num) i.an⟩
  have hb := e.wp.trans_le i.right
  obtain ⟨hz,hv⟩ := e.front i.l i.a i.lp.le i.lower i.an i.left
  let V := if s.tall then Q i.l i.a else i.top*P i.l i.a/0.873
  have hV : (if s.tall then qi s.l s.a else s.u*pi s.l s.a/q 873).Holds V := by
    unfold V; split
    · exact qi_ok i.hl i.ha i.an
    · exact (i.ht.mul (pi_ok i.hl i.ha i.an)).div c873
  have hu : u*q₀ ≤ V := by
    unfold V; split
    · exact (mul_le_of_le_one_left e.qp.le e.angle.2).trans hz
    · have hp := nonneg_of_mul_nonneg_right ((mul_nonneg e.angle.1 e.qp.le).trans hv) (div_pos e.hp hg)
      refine hv.trans ?_
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ (e.hp.le.trans (i.upper (by simpa using ‹¬s.tall = true›)))
        (i.upper (by simpa using ‹¬s.tall = true›)) (by norm_num) e.exponent.1) hp
  have hs := rows_ok e.exponent r (i.hl.div c894) (c32.mul i.ha)
    (qi_ok (i.hl.div i.hb) (c1000.div i.hb) (one_div_nonneg.mpr hb.le)) (qi_ok i.hl i.ha i.an) hV ht
  have hw := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left i.left
    (by norm_num : (0:ℝ) ≤ 0.032)) e.jp.le
  have hG := hs.good r c e.qp.le e.jp.le e.angle.2 hz hu (e.jump i.l i.b i.lp.le i.lower i.right)
    i.strong (hw.trans hA.le)
  have hx := div_le_div₀ e.hp.le i.lower hg e.exponent.2
  exact .inr ⟨hG.cap,hG.gain.trans (add_le_add (mul_le_mul_of_nonneg_right hx
    (dualGain_nonneg r.exp ⟨M_nn hG.fnn _,hG.cap⟩)) hw)⟩

theorem Covered.sound (e : Envelope h w q₀ j u γ) (c : Choice u β B) (i : InBox s h w u)
    (hs : Covered s) : Paid γ h w q₀ j β B := by
  obtain ⟨t,ht⟩ := hs
  induction t generalizing s with
  | leaf l => exact Box.sound e c i (leaf := l) ht
  | height x y ix iy =>
    simp only [Tree.check,Bool.and_eq_true,Bool.not_eq_true'] at ht
    have hm := (i.hl.add i.ht).div c2000
    rcases le_total h ((i.l+i.top)/2) with he|he
    · exact ix (s := s.low) {i with top := _,ht := hm,upper := fun _ => he} ht.1.2
    · exact iy (s := s.high) {i with l := _,hl := hm,lower := he, lp := by linarith only [i.lp,i.lower,i.upper ht.1.1]} ht.2
  | width x y ix iy =>
    simp only [Tree.check,Bool.and_eq_true] at ht
    have hm := (i.ha.add i.hb).div c2000
    rcases le_total w ((i.a+i.b)/2) with he|he
    · exact ix (s := s.left) {i with b := _,hb := hm,right := he} ht.1
    · exact iy (s := s.right) {i with a := _,ha := hm,left := he, an := by linarith only [i.an,i.left,i.right]} ht.2
end JointEntropy.PentCredit
