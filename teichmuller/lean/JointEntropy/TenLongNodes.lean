import JointEntropy.TenTariff
import JointEntropy.IntervalExp

/-!
# Long terminal lines: a rational cover of the middle widths

Use a single affine competitor for B on each closed subinterval.
Endpoints must pay the entire chord error 2 (y-x)² with this same
competitor; no interpolation of the optimal slope is required.
-/
noncomputable section
open Set
namespace JointEntropy.Ten

def affineGap (a v : ℝ) :=
  v * (midTime v + (a*(midTime v - 0.600) - E a)) - kernel 6.21 v

namespace LongCert
open Cert

/-- A proposed enclosure of ln(z) in billionths. I.log checks both sides. -/
private def guess (n : ℤ) : I :=
  ⟨(n-1)*10^33, (n+1)*10^33, true⟩

private def gapI (a v : I) (hE hx ht : ℤ) : I :=
  let one := q 1000
  let z := one-v
  let w := q 1580*a
  let e := q 3125/(q 1580*q 1580)*((one-w)*(one-w).log (guess hE) + w)
  let t := -(v.log (guess hx)) + q 173*z/v
  v * (t + (a*(t - q 600) - e)) - (one-one/q 6210)*z*(one-z.pow (q 6210) (guess ht))

private theorem gapI_sound {a x : I} {b t : ℝ} (ha : a.Holds b) (hx : x.Holds t)
    (hE hu hv : ℤ) : (gapI a x hE hu hv).Holds (affineGap b t) := by
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have d : (q 173).Holds 0.173 := by convert holds_q 173 using 1; norm_num
  have c : (q 600).Holds 0.600 := by convert holds_q 600 using 1; norm_num
  have k : (q 1580).Holds 1.58 := by convert holds_q 1580 using 1; norm_num
  have l : (q 3125).Holds 3.125 := by convert holds_q 3125 using 1; norm_num
  have p : (q 6210).Holds 6.21 := by convert holds_q 6210 using 1; norm_num
  have z := one.sub hx
  have w := k.mul ha
  have e := (l.div (k.mul k)).mul (((one.sub w).mul ((one.sub w).log (guess hE))).add w)
  have tm := (hx.log (guess hu)).neg.add ((d.mul z).div hx)
  unfold affineGap midTime E kernel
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
  decide (190 ≤ x ∧ x ≤ s.y ∧ s.y ≤ 500 ∧ 0 ≤ s.a ∧ s.a ≤ 430) &&
  err.lt (gapI (q s.a) (q x) s.he s.hu s.hv) &&
  err.lt (gapI (q s.a) (q s.y) s.he s.hw s.hz)

private def scale (x : ℤ) := (x:ℝ)/1000

private def Segment (x y : ℤ) : Prop :=
  ∀ v ∈ Icc (scale x) (scale y),
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.430 ∧ l ∈ Icc (0.19:ℝ) 0.5 ∧ r ∈ Icc (0.19:ℝ) 0.5 ∧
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
      (show (s.a:ℝ) ≤ 430 by exact_mod_cast h₅)]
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
  refine chain (piece 190 ⟨249, 341, -773880126, -1660731207, -210721031, -1390302383, -286349627⟩ (by decide +kernel)) ?_
  refine chain (piece 249 ⟨280, 290, -612858349, -1390302383, -286349627, -1272965676, -328504067⟩ (by decide +kernel)) ?_
  refine chain (piece 280 ⟨297, 264, -539773946, -1272965676, -328504067, -1214023140, -352398387⟩ (by decide +kernel)) ?_
  refine chain (piece 297 ⟨307, 251, -505141807, -1214023140, -352398387, -1180907531, -366725280⟩ (by decide +kernel)) ?_
  refine chain (piece 307 ⟨314, 242, -481849516, -1180907531, -366725280, -1158362293, -376877651⟩ (by decide +kernel)) ?_
  refine chain (piece 314 ⟨321, 235, -464101084, -1158362293, -376877651, -1136314156, -387134151⟩ (by decide +kernel)) ?_
  refine chain (piece 321 ⟨329, 228, -446662173, -1136314156, -387134151, -1111697528, -398986142⟩ (by decide +kernel)) ?_
  refine chain (piece 329 ⟨340, 219, -424678509, -1111697528, -398986142, -1078809661, -415515444⟩ (by decide +kernel)) ?_
  refine chain (piece 340 ⟨359, 205, -391414285, -1078809661, -415515444, -1024432890, -444725822⟩ (by decide +kernel)) ?_
  refine chain (piece 359 ⟨391, 182, -339059581, -1024432890, -444725822, -939047719, -495937011⟩ (by decide +kernel)) ?_
  refine chain (piece 391 ⟨444, 145, -260196616, -939047719, -495937011, -811930717, -586986985⟩ (by decide +kernel)) ?_
  exact piece 444 ⟨500, 101, -173853512, -811930717, -586986985, -693147181, -693147181⟩ (by decide +kernel)

theorem cover {v : ℝ} (hv : v ∈ Icc (0.19:ℝ) 0.5) :
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.430 ∧ l ∈ Icc (0.19:ℝ) 0.5 ∧ r ∈ Icc (0.19:ℝ) 0.5 ∧
      v ∈ Icc l r ∧ 2*(r-l)^2 < affineGap a l ∧ 2*(r-l)^2 < affineGap a r := by
  apply nodes v
  norm_num [scale]
  constructor <;> linarith only [hv.1, hv.2]

end LongCert
end JointEntropy.Ten

