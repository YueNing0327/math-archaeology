import JointEntropy.NineTariff
import JointEntropy.IntervalExp

/-!
# Long terminal lines: a rational cover of the middle widths

Use a single affine competitor for B on each closed subinterval.
Endpoints must pay the entire chord error 2 (y-x)² with this same
competitor; no interpolation of the optimal slope is required.
-/
noncomputable section
open Set
namespace JointEntropy.Nine

def longTime (v : ℝ) := -Real.log v + (1/6)*(1-v)/v

def affineGap (a v : ℝ) :=
  v * (longTime v + (a*(longTime v - 0.262) - E a)) - kernel 6.42 v

namespace LongCert
open Cert

/-- A proposed enclosure of ln(z) in billionths. I.log checks both sides. -/
private def guess (n : ℤ) : I :=
  ⟨(n-1)*10^33, (n+1)*10^33, true⟩

private def gapI (a v : I) (hE hx ht : ℤ) : I :=
  let one := q 1000
  let z := one-v
  let w := q 250*a
  let e := q 4800/(q 250*q 250)*((one-w)*(one-w).log (guess hE) + w)
  let t := -(v.log (guess hx)) + (one/q 6000)*z/v
  v * (t + (a*(t - q 262) - e)) - (one-one/q 6420)*z*(one-z.pow (q 6420) (guess ht))

private theorem gapI_sound {a x : I} {b t : ℝ} (ha : a.Holds b) (hx : x.Holds t)
    (hE hu hv : ℤ) : (gapI a x hE hu hv).Holds (affineGap b t) := by
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have six : (q 6000).Holds 6 := by convert holds_q 6000 using 1; norm_num
  have d := one.div six
  have c : (q 262).Holds 0.262 := by convert holds_q 262 using 1; norm_num
  have k : (q 250).Holds 0.25 := by convert holds_q 250 using 1; norm_num
  have l : (q 4800).Holds 4.8 := by convert holds_q 4800 using 1; norm_num
  have p : (q 6420).Holds 6.42 := by convert holds_q 6420 using 1; norm_num
  have z := one.sub hx
  have w := k.mul ha
  have e := (l.div (k.mul k)).mul (((one.sub w).mul ((one.sub w).log (guess hE))).add w)
  have tm := (hx.log (guess hu)).neg.add ((d.mul z).div hx)
  unfold affineGap longTime E kernel
  rw [sq]
  exact (hx.mul (tm.add ((ha.mul (tm.sub c)).sub e))).sub
    (((one.sub (one.div p)).mul z).mul (one.sub (z.pow p (guess hv))))

/-- All widths and slopes in thousandths. The last five entries are
logarithm hints for the energy and both endpoints. -/
private structure Step where
  y : ℤ
  a : ℤ
  he : ℤ
  hu : ℤ
  hv : ℤ
  hw : ℤ
  hz : ℤ

private def check (x : ℤ) (s : Step) : Bool :=
  let w := q s.y-q x
  let err := q 2000*w*w
  decide (190 ≤ x ∧ x ≤ s.y ∧ s.y ≤ 500 ∧ 0 ≤ s.a ∧ s.a ≤ 505) &&
  err.lt (gapI (q s.a) (q x) s.he s.hu s.hv) &&
  err.lt (gapI (q s.a) (q s.y) s.he s.hw s.hz)

private def scale (x : ℤ) := (x:ℝ)/1000

private def Segment (x y : ℤ) : Prop :=
  ∀ v ∈ Icc (scale x) (scale y),
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.505 ∧ l ∈ Icc (0.19:ℝ) 0.5 ∧ r ∈ Icc (0.19:ℝ) 0.5 ∧
      v ∈ Icc l r ∧ 2*(r-l)^2 < affineGap a l ∧ 2*(r-l)^2 < affineGap a r

private theorem check_sound {x : ℤ} {s : Step} (h : check x s) : Segment x s.y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅⟩, hl⟩, hr⟩ := h
  have w := (holds_q s.y).sub (holds_q x)
  have two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have err := (two.mul w).mul w
  intro v hv
  refine ⟨scale s.a, scale x, scale s.y, ?_, ?_, ?_, hv, ?_, ?_⟩
  · unfold scale
    constructor <;> linarith only [(show (0:ℝ) ≤ s.a by exact_mod_cast h₄),
      (show (s.a:ℝ) ≤ 505 by exact_mod_cast h₅)]
  · unfold scale
    constructor <;> linarith only [(show (190:ℝ) ≤ x by exact_mod_cast h₁),
      (show (x:ℝ) ≤ 500 by exact_mod_cast h₂.trans h₃)]
  · unfold scale
    constructor <;> linarith only [(show (190:ℝ) ≤ s.y by exact_mod_cast h₁.trans h₂),
      (show (s.y:ℝ) ≤ 500 by exact_mod_cast h₃)]
  · rw [sq, ← mul_assoc]
    exact err.lt (gapI_sound (holds_q s.a) (holds_q x) s.he s.hu s.hv) hl
  · rw [sq, ← mul_assoc]
    exact err.lt (gapI_sound (holds_q s.a) (holds_q s.y) s.he s.hw s.hz) hr

private theorem chain {x y z : ℤ} (h : Segment x y) (k : Segment y z) : Segment x z := by
  intro v hv
  rcases le_total v (scale y) with hl | hr
  · exact h v ⟨hv.1, hl⟩
  · exact k v ⟨hr, hv.2⟩

private theorem piece (x : ℤ) (s : Step) (h : check x s) : Segment x s.y := check_sound h

set_option maxHeartbeats 1000000 in
private theorem nodes : Segment 190 500 := by
  refine chain (piece 190 ⟨243, 371, -97337233, -1660731207, -210721031, -1414693836, -278392026⟩ (by decide +kernel)) ?_
  refine chain (piece 243 ⟨271, 316, -82295243, -1414693836, -278392026, -1305636458, -316081547⟩ (by decide +kernel)) ?_
  refine chain (piece 271 ⟨290, 288, -74723546, -1305636458, -316081547, -1237874356, -342490309⟩ (by decide +kernel)) ?_
  refine chain (piece 290 ⟨309, 268, -69350078, -1237874356, -342490309, -1174414002, -369615455⟩ (by decide +kernel)) ?_
  refine chain (piece 309 ⟨330, 249, -64271890, -1174414002, -369615455, -1108662625, -400477567⟩ (by decide +kernel)) ?_
  refine chain (piece 330 ⟨363, 225, -57893978, -1108662625, -400477567, -1013352445, -450985623⟩ (by decide +kernel)) ?_
  refine chain (piece 363 ⟨417, 191, -48927674, -1013352445, -450985623, -874669057, -539568093⟩ (by decide +kernel)) ?_
  exact piece 417 ⟨500, 146, -37182791, -874669057, -539568093, -693147181, -693147181⟩ (by decide +kernel)

theorem cover {v : ℝ} (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.505 ∧ l ∈ Icc (0.19:ℝ) 0.5 ∧ r ∈ Icc (0.19:ℝ) 0.5 ∧
      v ∈ Icc l r ∧ 2*(r-l)^2 < affineGap a l ∧ 2*(r-l)^2 < affineGap a r := by
  apply nodes v
  norm_num [scale]
  constructor <;> linarith only [hv.1, hv.2]

end LongCert
end JointEntropy.Nine

