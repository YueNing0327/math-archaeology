import JointEntropy.IntervalEnvelopeDefs
import JointEntropy.IntervalOps
import JointEntropy.IntervalExp
import JointEntropy.MidBridge
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Soundness of the three-branch envelope certificate of unified_mid.py.
The same value of 1+a is used both outside and under every logarithm. -/
namespace JointEntropy.Cert

private theorem env_zero : (q 0).Holds 0 := by simpa using holds_q 0
private theorem env_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem env_two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem env_d : (q 173).Holds 0.173 := by convert holds_q 173 using 1; norm_num
private theorem env_logTwo : logTwoLower.Holds 0.693147180 := by
  intro _
  norm_num [logTwoLower, v, S]

/-- The lower rounding of log 2 is safe in *both* affine penalties:
their multipliers are N and N(1-B), respectively. -/
private theorem envelope_real {f x d r b t : ℝ} (hr : 0 < r) (hb : b ≤ 1) (ht : 0 ≤ t)
    (hl : f*(1+x)*Real.log ((1+x)/x) - 2*0.693147180/0.173*r ≤ t)
    (hu : f*(1+x)*Real.log ((1+x)/(x+d*b)) - 2*0.693147180/0.173*r*(1-b) ≤ t)
    (hp : let y := min b (2*r*x/((f*(1+x)-2*r)*d))
          f*(1+x)*Real.log ((1+x)/(x+d*y)) + 2*r*Real.log y ≤ t) :
    midEnvelope f x d r b ≤ t := by
  have hfee : 2*0.693147180/0.173*r ≤ 2*Real.log 2/0.173*r :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) (by norm_num))
      (by norm_num)) hr.le
  unfold midEnvelope demand
  dsimp only
  refine max_le ht (max_le (max_le ?_ ?_) hp)
  · rw [add_zero]
    exact (sub_le_sub le_rfl hfee).trans hl
  · exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hfee (sub_nonneg.mpr hb))).trans hu

/-- All three branches are checked against the lower endpoint of T.
No sign, validity, or accuracy assumptions are imposed on the hint list. -/
theorem envelope_sound {F a D N B T : I} {f x d r b t : ℝ} {h : List I}
    (hf : F.Holds f) (hx : a.Holds x) (hd : D.Holds d) (hr : N.Holds r)
    (hb : B.Holds b) (ht : T.Holds t) (hc : envelope F a D N B T h = true) :
    0 < x ∧ 0 < d ∧ 0 < r ∧ 2*r < f*(1+x) ∧ midEnvelope f x d r b ≤ t := by
  simp only [envelope, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha₀, hd₀⟩, hr₀⟩, hw₀⟩, hb₁⟩, ht₀⟩, hl⟩, hu⟩, hp⟩ := hc
  have hU := env_one.add hx
  have hw := hf.mul hU
  have hz := env_two.mul hr
  have hy := hb.cap ((hz.mul hx).div ((hw.sub hz).mul hd))
  have hfee := ((env_two.mul env_logTwo).div env_d).mul hr
  have hlogA := (hU.div hx).log (h.getD 0 (q 0))
  have hlogB := (hU.div (hx.add (hd.mul hb))).log (h.getD 1 (q 0))
  have hlogY := (hU.div (hx.add (hd.mul hy))).log (h.getD 2 (q 0))
  have hlog := hy.log (h.getD 3 (q 0))
  exact ⟨hx.pos ha₀, hd.pos hd₀, hr.pos hr₀, hz.lt hw hw₀,
    envelope_real (hr.pos hr₀) (hb.le env_one hb₁) (env_zero.le ht ht₀)
      (((hw.mul hlogA).sub hfee).le ht hl)
      (((hw.mul hlogB).sub (hfee.mul (env_one.sub hb))).le ht hu)
      (((hw.mul hlogY).add (hz.mul hlog)).le ht hp)⟩

end JointEntropy.Cert

