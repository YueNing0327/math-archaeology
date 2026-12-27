import JointEntropy.OctTariff
import JointEntropy.IntervalExp

/-!
# eight-normal.md §3: affine competitors for long terminal lines

Use a single affine competitor for B on each closed subinterval.
The same competitor pays the entire chord error 2 (y-x)² at both
ends, leaving more than the manuscript's 7/10000 throughout the piece.
-/
noncomputable section
open Set
namespace JointEntropy.Oct

def longTime (v : ℝ) := -Real.log v + (1/6)*(1-v)/v

def affineGap (a v : ℝ) :=
  v * (longTime v + (a*(longTime v - 0.259) - E a)) - kernel 6.70 v

namespace LongCert
open Cert

/-- A proposed enclosure of ln(z) in billionths. I.log checks both sides. -/
private def guess (n : ℤ) : I :=
  ⟨(n-1)*10^33, (n+1)*10^33, true⟩

private def gapI (a v : I) (hE hx ht : ℤ) : I :=
  let one := q 1000
  let z := one-v
  let w := q 100*a
  let e := q 4120/(q 100*q 100)*((one-w)*(one-w).log (guess hE) + w)
  let t := -(v.log (guess hx)) + (one/q 6000)*z/v
  v * (t + (a*(t - q 259) - e)) - (one-one/q 6700)*z*(one-z.pow (q 6700) (guess ht))

private theorem gapI_sound {a x : I} {b t : ℝ} (ha : a.Holds b) (hx : x.Holds t)
    (hE hu hv : ℤ) : (gapI a x hE hu hv).Holds (affineGap b t) := by
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have six : (q 6000).Holds 6 := by convert holds_q 6000 using 1; norm_num
  have d := one.div six
  have c : (q 259).Holds 0.259 := by convert holds_q 259 using 1; norm_num
  have k : (q 100).Holds 0.10 := by convert holds_q 100 using 1; norm_num
  have l : (q 4120).Holds 4.12 := by convert holds_q 4120 using 1; norm_num
  have p : (q 6700).Holds 6.70 := by convert holds_q 6700 using 1; norm_num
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
  let err := (q 7000/q 10000000) + q 2000*w*w
  decide (190 ≤ x ∧ x ≤ s.y ∧ s.y ≤ 500 ∧ 0 ≤ s.a ∧ s.a ≤ 611) &&
  err.lt (gapI (q s.a) (q x) s.he s.hu s.hv) &&
  err.lt (gapI (q s.a) (q s.y) s.he s.hw s.hz)

private def scale (x : ℤ) := (x:ℝ)/1000

private def Segment (x y : ℤ) : Prop :=
  ∀ v ∈ Icc (scale x) (scale y),
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.611 ∧ l ∈ Icc (0.19:ℝ) 0.5 ∧ r ∈ Icc (0.19:ℝ) 0.5 ∧
      v ∈ Icc l r ∧ 7/10000 + 2*(r-l)^2 < affineGap a l ∧ 7/10000 + 2*(r-l)^2 < affineGap a r

private theorem check_sound {x : ℤ} {s : Step} (h : check x s) : Segment x s.y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅⟩, hl⟩, hr⟩ := h
  have w := (holds_q s.y).sub (holds_q x)
  have two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have seven : (q 7000).Holds 7 := by convert holds_q 7000 using 1; norm_num
  have ten : (q 10000000).Holds 10000 := by convert holds_q 10000000 using 1; norm_num
  have err := (seven.div ten).add ((two.mul w).mul w)
  intro v hv
  refine ⟨scale s.a, scale x, scale s.y, ?_, ?_, ?_, hv, ?_, ?_⟩
  · unfold scale
    constructor <;> linarith only [(show (0:ℝ) ≤ s.a by exact_mod_cast h₄),
      (show (s.a:ℝ) ≤ 611 by exact_mod_cast h₅)]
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
  refine chain (piece 190 ⟨245, 395, -40301297, -1660731207, -210721031, -1406497068, -281037530⟩ (by decide +kernel)) ?_
  refine chain (piece 245 ⟨272, 355, -36145447, -1406497068, -281037530, -1301953213, -317454231⟩ (by decide +kernel)) ?_
  refine chain (piece 272 ⟨287, 335, -34073980, -1301953213, -317454231, -1248273063, -338273859⟩ (by decide +kernel)) ?_
  refine chain (piece 287 ⟨298, 321, -32626503, -1248273063, -338273859, -1210661792, -353821875⟩ (by decide +kernel)) ?_
  refine chain (piece 298 ⟨309, 321, -32626503, -1210661792, -353821875, -1174414002, -369615455⟩ (by decide +kernel)) ?_
  refine chain (piece 309 ⟨324, 308, -31284290, -1174414002, -369615455, -1127011763, -391562203⟩ (by decide +kernel)) ?_
  refine chain (piece 324 ⟨349, 291, -29531803, -1127011763, -391562203, -1052683357, -429245637⟩ (by decide +kernel)) ?_
  refine chain (piece 349 ⟨392, 265, -26857454, -1052683357, -429245637, -936493439, -497580397⟩ (by decide +kernel)) ?_
  refine chain (piece 392 ⟨463, 225, -22756987, -936493439, -497580397, -770028225, -621757184⟩ (by decide +kernel)) ?_
  exact piece 463 ⟨500, 170, -17146159, -770028225, -621757184, -693147181, -693147181⟩ (by decide +kernel)

theorem cover {v : ℝ} (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.611 ∧ l ∈ Icc (0.19:ℝ) 0.5 ∧ r ∈ Icc (0.19:ℝ) 0.5 ∧
      v ∈ Icc l r ∧ 7/10000 + 2*(r-l)^2 < affineGap a l ∧ 7/10000 + 2*(r-l)^2 < affineGap a r := by
  apply nodes v
  norm_num [scale]
  constructor <;> linarith only [hv.1, hv.2]

end LongCert
end JointEntropy.Oct
