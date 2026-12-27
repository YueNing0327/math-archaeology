import JointEntropy.NineCells
import JointEntropy.NineEnvelope
import JointEntropy.IntervalOps
import JointEntropy.IntervalExp

/-! Soundness of the nine-dimensional envelope test with independent
numerator and weight. All four logarithm hints go through I.Holds.log,
as does the fixed enclosure for log 2. -/
namespace JointEntropy.Nine.Check
open JointEntropy.Cert

private theorem env_zero : (Cert.q 0).Holds 0 := by simpa using holds_q 0
private theorem env_one : (Cert.q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem env_two : (Cert.q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem env_twelve : (Cert.q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num

theorem logTwo_holds : logTwo.Holds (Real.log 2) := by
  unfold logTwo
  exact env_two.log _

/-- The test compares the upper endpoints of the two affine terms and
the logarithmic peak to the lower endpoint of T. The extra check B ≤ 1
is not needed here: the fee uses an interval for the actual log 2. -/
theorem env_sound {U W A D N B T : Cert.I} {u w a d r b t : ℝ} {h : List Cert.I}
    (hu : U.Holds u) (hw : W.Holds w) (ha : A.Holds a) (hd : D.Holds d)
    (hr : N.Holds r) (hb : B.Holds b) (ht : T.Holds t)
    (hc : env U W A D N B T h = true) :
    0 < u ∧ 0 < a ∧ 0 < d ∧ 0 < r ∧ 2*r < w ∧ Nine.env u w a d r b ≤ t := by
  simp only [env, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu₀, ha₀⟩, hd₀⟩, hr₀⟩, hw₀⟩, _⟩, ht₀⟩, hl⟩, hright⟩, hp⟩ := hc
  have hz := env_two.mul hr
  have hy := hb.cap ((hz.mul ha).div ((hw.sub hz).mul hd))
  have hfee := (env_twelve.mul logTwo_holds).mul hr
  have hlogA := (hu.div ha).log (hint h 0)
  have hlogB := (hu.div (ha.add (hd.mul hb))).log (hint h 1)
  have hlogY := (hu.div (ha.add (hd.mul hy))).log (hint h 2)
  have hlog := hy.log (hint h 3)
  refine ⟨hu.pos hu₀, ha.pos ha₀, hd.pos hd₀, hr.pos hr₀, hz.lt hw hw₀, ?_⟩
  unfold Nine.env A₀
  exact max_le (env_zero.le ht ht₀) (max_le
    (max_le (((hw.mul hlogA).sub hfee).le ht hl)
      (((hw.mul hlogB).sub (hfee.mul (env_one.sub hb))).le ht hright))
    (((hw.mul hlogY).add (hz.mul hlog)).le ht hp))

end JointEntropy.Nine.Check
