import JointEntropy.SeptTariff
import JointEntropy.IntervalExp

/-!
# seven-normal.md §2: affine competitors for long terminal lines

Use a single affine competitor for B on each closed subinterval.
The same competitor pays the entire chord error 2 (y-x)² at both
ends, leaving more than the manuscript's 1/4000 throughout the piece.
-/
noncomputable section
open Set
namespace JointEntropy.Sept

def longTime (v : ℝ) := -Real.log v + (1/6)*(1-v)/v

def affineGap (a v : ℝ) :=
  v * (longTime v + (a*(longTime v - 0.2845) - E a)) - kernel 7.141 v

namespace LongCert
open Cert

/-- A proposed enclosure of ln(z) in billionths. I.log checks both sides. -/
private def guess (n : ℤ) : I :=
  ⟨(n-1)*10^33, (n+1)*10^33, true⟩

private def gapI (a v : I) (hx ht : ℤ) : I :=
  let one := q 1000
  let z := one-v
  let e := q 3320*(a*a)/q 2000
  let t := -(v.log (guess hx)) + (one/q 6000)*z/v
  v * (t + (a*(t - q 2845/q 10000) - e)) - (one-one/q 7141)*z*(one-z.pow (q 7141) (guess ht))

private theorem gapI_sound {a x : I} {b t : ℝ} (ha : a.Holds b) (hx : x.Holds t)
    (hu hv : ℤ) : (gapI a x hu hv).Holds (affineGap b t) := by
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have six : (q 6000).Holds 6 := by convert holds_q 6000 using 1; norm_num
  have d := one.div six
  have c : (q 2845/q 10000).Holds 0.2845 := by
    convert (holds_q 2845).div (holds_q 10000) using 1; norm_num
  have two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have l : (q 3320).Holds 3.32 := by convert holds_q 3320 using 1; norm_num
  have p : (q 7141).Holds 7.141 := by convert holds_q 7141 using 1; norm_num
  have z := one.sub hx
  have e := (l.mul (ha.mul ha)).div two
  have tm := (hx.log (guess hu)).neg.add ((d.mul z).div hx)
  unfold affineGap longTime E kernel
  rw [sq]
  exact (hx.mul (tm.add ((ha.mul (tm.sub c)).sub e))).sub
    (((one.sub (one.div p)).mul z).mul (one.sub (z.pow p (guess hv))))

/-- All widths and slopes in thousandths. The last four entries are
logarithm hints for both endpoints. -/
private structure Step where
  y : ℤ
  a : ℤ
  hu : ℤ
  hv : ℤ
  hw : ℤ
  hz : ℤ

private def check (x : ℤ) (s : Step) : Bool :=
  let w := q s.y-q x
  let err := (q 1000/q 4000000) + q 2000*w*w
  decide (190 ≤ x ∧ x ≤ s.y ∧ s.y ≤ 600 ∧ 0 ≤ s.a ∧ s.a ≤ 774) &&
  err.lt (gapI (q s.a) (q x) s.hu s.hv) &&
  err.lt (gapI (q s.a) (q s.y) s.hw s.hz)

private def scale (x : ℤ) := (x:ℝ)/1000

private def Segment (x y : ℤ) : Prop :=
  ∀ v ∈ Icc (scale x) (scale y),
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.774 ∧ l ∈ Icc (0.19:ℝ) 0.6 ∧ r ∈ Icc (0.19:ℝ) 0.6 ∧
      v ∈ Icc l r ∧ 1/4000 + 2*(r-l)^2 < affineGap a l ∧ 1/4000 + 2*(r-l)^2 < affineGap a r

private theorem check_sound {x : ℤ} {s : Step} (h : check x s) : Segment x s.y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅⟩, hl⟩, hr⟩ := h
  have w := (holds_q s.y).sub (holds_q x)
  have two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have four : (q 4000000).Holds 4000 := by convert holds_q 4000000 using 1; norm_num
  have err := (one.div four).add ((two.mul w).mul w)
  intro v hv
  refine ⟨scale s.a, scale x, scale s.y, ?_, ?_, ?_, hv, ?_, ?_⟩
  · unfold scale
    constructor <;> linarith only [(show (0:ℝ) ≤ s.a by exact_mod_cast h₄),
      (show (s.a:ℝ) ≤ 774 by exact_mod_cast h₅)]
  · unfold scale
    constructor <;> linarith only [(show (190:ℝ) ≤ x by exact_mod_cast h₁),
      (show (x:ℝ) ≤ 600 by exact_mod_cast h₂.trans h₃)]
  · unfold scale
    constructor <;> linarith only [(show (190:ℝ) ≤ s.y by exact_mod_cast h₁.trans h₂),
      (show (s.y:ℝ) ≤ 600 by exact_mod_cast h₃)]
  · rw [sq, ← mul_assoc]
    exact err.lt (gapI_sound (holds_q s.a) (holds_q x) s.hu s.hv) hl
  · rw [sq, ← mul_assoc]
    exact err.lt (gapI_sound (holds_q s.a) (holds_q s.y) s.hw s.hz) hr

private theorem chain {x y z : ℤ} (h : Segment x y) (k : Segment y z) : Segment x z := by
  intro v hv
  rcases le_total v (scale y) with hl | hr
  · exact h v ⟨hv.1, hl⟩
  · exact k v ⟨hr, hv.2⟩

private theorem piece (x : ℤ) (s : Step) (h : check x s) : Segment x s.y := check_sound h

set_option maxHeartbeats 1000000 in
private theorem nodes : Segment 190 600 := by
  refine chain (piece 190 ⟨246, 491, -1660731207, -210721031, -1402423743, -282362911⟩ (by decide +kernel)) ?_
  refine chain (piece 246 ⟨273, 439, -1402423743, -282362911, -1298283484, -318828801⟩ (by decide +kernel)) ?_
  refine chain (piece 273 ⟨287, 415, -1298283484, -318828801, -1248273063, -338273859⟩ (by decide +kernel)) ?_
  refine chain (piece 287 ⟨296, 400, -1248273063, -338273859, -1217395825, -350976923⟩ (by decide +kernel)) ?_
  refine chain (piece 296 ⟨303, 390, -1217395825, -350976923, -1194022473, -360969868⟩ (by decide +kernel)) ?_
  refine chain (piece 303 ⟨310, 389, -1194022473, -360969868, -1171182982, -371063681⟩ (by decide +kernel)) ?_
  refine chain (piece 310 ⟨320, 379, -1171182982, -371063681, -1139434283, -385662481⟩ (by decide +kernel)) ?_
  refine chain (piece 320 ⟨337, 364, -1139434283, -385662481, -1087672349, -410980289⟩ (by decide +kernel)) ?_
  refine chain (piece 337 ⟨367, 341, -1087672349, -410980289, -1002393431, -457284857⟩ (by decide +kernel)) ?_
  refine chain (piece 367 ⟨419, 303, -1002393431, -457284857, -869884359, -543004522⟩ (by decide +kernel)) ?_
  refine chain (piece 419 ⟨502, 246, -869884359, -543004522, -689155159, -697155202⟩ (by decide +kernel)) ?_
  exact piece 502 ⟨600, 172, -689155159, -697155202, -510825624, -916290732⟩ (by decide +kernel)

theorem cover {v : ℝ} (hv : v ∈ Icc (0.19:ℝ) 0.6) :
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.774 ∧ l ∈ Icc (0.19:ℝ) 0.6 ∧ r ∈ Icc (0.19:ℝ) 0.6 ∧
      v ∈ Icc l r ∧ 1/4000 + 2*(r-l)^2 < affineGap a l ∧ 1/4000 + 2*(r-l)^2 < affineGap a r := by
  apply nodes v
  norm_num [scale]
  constructor <;> linarith only [hv.1, hv.2]

end LongCert
end JointEntropy.Sept
