import JointEntropy.SixEnvelope
import JointEntropy.Layer
import JointEntropy.IntervalExp

/-! six-normal.md §3. Each closed interval uses a single affine lower
bound for the spliced price. Both endpoints pay the full curvature
error 2.5*(y-x)², leaving a strict uniform reserve of 1/5000.
All logarithm guesses are checked on both sides by I.log. -/

noncomputable section
open Set
namespace JointEntropy.Hex

def longTime (v : ℝ) := -Real.log v + 0.157*(1-v)/v

/-- Parameterize the tangent by the additional slope above 0.29.
Rounding K₁ down in the denominator makes the intercept smaller. -/
def supportLine (a t : ℝ) :=
  0.35/3-0.06/4 + (0.29+a)*(t-1) - a^2/(2*0.518)

def affineGap (a v : ℝ) :=
  v * (longTime v + supportLine a (longTime v)) - kernel 7.916331 v

namespace LongCert
open Cert

private def guess (n : ℤ) : I :=
  ⟨(n-1)*10^33, (n+1)*10^33, true⟩

private def gapI (a v : I) (hx ht : ℤ) : I :=
  let one := q 1000
  let z := one-v
  let p := q 7916331/q 1000000
  let t := -(v.log (guess hx)) + q 157*z/v
  let L := q 350/q 3000 - q 60/q 4000 + (q 290+a)*(t-one) - a*a/(q 2000*q 518)
  v * (t + L) - (one-one/p)*z*(one-z.pow p (guess ht))

private theorem gapI_sound {a x : I} {b t : ℝ} (ha : a.Holds b) (hx : x.Holds t)
    (hu hv : ℤ) : (gapI a x hu hv).Holds (affineGap b t) := by
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have three : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
  have four : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
  have u : (q 350).Holds 0.35 := by convert holds_q 350 using 1; norm_num
  have v : (q 60).Holds 0.06 := by convert holds_q 60 using 1; norm_num
  have m : (q 290).Holds 0.29 := by convert holds_q 290 using 1; norm_num
  have k : (q 518).Holds 0.518 := by convert holds_q 518 using 1; norm_num
  have d : (q 157).Holds 0.157 := by convert holds_q 157 using 1; norm_num
  have p : (q 7916331/q 1000000).Holds 7.916331 := by
    convert (holds_q 7916331).div (holds_q 1000000) using 1; norm_num
  have z := one.sub hx
  have tm := (hx.log (guess hu)).neg.add ((d.mul z).div hx)
  have l := (((u.div three).sub (v.div four)).add
    ((m.add ha).mul (tm.sub one))).sub ((ha.mul ha).div (two.mul k))
  unfold affineGap longTime supportLine kernel
  rw [sq]
  exact (hx.mul (tm.add l)).sub (((one.sub (one.div p)).mul z).mul (one.sub (z.pow p (guess hv))))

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
  let err := (q 1000/q 5000000) + q 2500*w*w
  decide (180 ≤ x ∧ x ≤ s.y ∧ s.y ≤ 600 ∧ 0 ≤ s.a ∧ s.a ≤ 245) &&
  err.lt (gapI (q s.a) (q x) s.hu s.hv) &&
  err.lt (gapI (q s.a) (q s.y) s.hw s.hz)

private def scale (x : ℤ) := (x:ℝ)/1000

private def Segment (x y : ℤ) : Prop :=
  ∀ v ∈ Icc (scale x) (scale y),
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.245 ∧ l ∈ Icc (0.18:ℝ) 0.6 ∧ r ∈ Icc (0.18:ℝ) 0.6 ∧
      v ∈ Icc l r ∧ 1/5000 + 2.5*(r-l)^2 < affineGap a l ∧ 1/5000 + 2.5*(r-l)^2 < affineGap a r

private theorem check_sound {x : ℤ} {s : Step} (h : check x s) : Segment x s.y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h₁,h₂,h₃,h₄,h₅⟩, hl⟩, hr⟩ := h
  have w := (holds_q s.y).sub (holds_q x)
  have errCoeff : (q 2500).Holds 2.5 := by convert holds_q 2500 using 1; norm_num
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have five : (q 5000000).Holds 5000 := by convert holds_q 5000000 using 1; norm_num
  have err := (one.div five).add ((errCoeff.mul w).mul w)
  intro v hv
  refine ⟨scale s.a, scale x, scale s.y, ?_, ?_, ?_, hv, ?_, ?_⟩
  · unfold scale
    constructor <;> linarith only [(show (0:ℝ) ≤ s.a by exact_mod_cast h₄),
      (show (s.a:ℝ) ≤ 245 by exact_mod_cast h₅)]
  · unfold scale
    constructor <;> linarith only [(show (180:ℝ) ≤ x by exact_mod_cast h₁),
      (show (x:ℝ) ≤ 600 by exact_mod_cast h₂.trans h₃)]
  · unfold scale
    constructor <;> linarith only [(show (180:ℝ) ≤ s.y by exact_mod_cast h₁.trans h₂),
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

set_option maxHeartbeats 2000000 in
private theorem nodes : Segment 180 600 := by
  refine chain (piece 180 ⟨222, 245, -1714798428, -198450939, -1505077897, -251028755⟩ (by decide +kernel)) ?_
  refine chain (piece 222 ⟨248, 245, -1505077897, -251028755, -1394326533, -285018955⟩ (by decide +kernel)) ?_
  refine chain (piece 248 ⟨266, 245, -1394326533, -285018955, -1324258970, -309246250⟩ (by decide +kernel)) ?_
  refine chain (piece 266 ⟨280, 245, -1324258970, -309246250, -1272965676, -328504067⟩ (by decide +kernel)) ?_
  refine chain (piece 280 ⟨292, 245, -1272965676, -328504067, -1231001477, -345311185⟩ (by decide +kernel)) ?_
  refine chain (piece 292 ⟨302, 245, -1231001477, -345311185, -1197328262, -359536176⟩ (by decide +kernel)) ?_
  refine chain (piece 302 ⟨310, 245, -1197328262, -359536176, -1171182982, -371063681⟩ (by decide +kernel)) ?_
  refine chain (piece 310 ⟨317, 245, -1171182982, -371063681, -1148853505, -381260419⟩ (by decide +kernel)) ?_
  refine chain (piece 317 ⟨322, 240, -1148853505, -381260419, -1133203733, -388607991⟩ (by decide +kernel)) ?_
  refine chain (piece 322 ⟨327, 235, -1133203733, -388607991, -1117795108, -396009949⟩ (by decide +kernel)) ?_
  refine chain (piece 327 ⟨332, 228, -1117795108, -396009949, -1102620310, -403467105⟩ (by decide +kernel)) ?_
  refine chain (piece 332 ⟨340, 217, -1102620310, -403467105, -1078809661, -415515444⟩ (by decide +kernel)) ?_
  refine chain (piece 340 ⟨352, 199, -1078809661, -415515444, -1044124103, -433864583⟩ (by decide +kernel)) ?_
  refine chain (piece 352 ⟨372, 173, -1044124103, -433864583, -988861425, -465215113⟩ (by decide +kernel)) ?_
  refine chain (piece 372 ⟨405, 132, -988861425, -465215113, -903868212, -519193873⟩ (by decide +kernel)) ?_
  refine chain (piece 405 ⟨457, 70, -903868212, -519193873, -783071888, -610645959⟩ (by decide +kernel)) ?_
  refine chain (piece 457 ⟨533, 0, -783071888, -610645959, -629233855, -761426021⟩ (by decide +kernel)) ?_
  exact piece 533 ⟨600, 0, -629233855, -761426021, -510825624, -916290732⟩ (by decide +kernel)

theorem cover {v : ℝ} (hv : v ∈ Icc (0.18:ℝ) 0.6) :
    ∃ a l r : ℝ, a ∈ Icc (0:ℝ) 0.245 ∧ l ∈ Icc (0.18:ℝ) 0.6 ∧ r ∈ Icc (0.18:ℝ) 0.6 ∧
      v ∈ Icc l r ∧ 1/5000 + 2.5*(r-l)^2 < affineGap a l ∧ 1/5000 + 2.5*(r-l)^2 < affineGap a r := by
  apply nodes v
  norm_num [scale]
  constructor <;> linarith only [hv.1, hv.2]

end LongCert
end JointEntropy.Hex
