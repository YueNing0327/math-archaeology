import JointEntropy.IntervalEnvelope
import JointEntropy.IntervalTallReal
import JointEntropy.IntervalCells

/-! Soundness of the large-height cells in unified_mid.py. The loss N
uses the same lower endpoint for L as the separate retention check. -/
namespace JointEntropy.Cert
open MidTall

private theorem qt_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem qt_quarter : (q 250).Holds (1/4) := by convert holds_q 250 using 1; norm_num
private theorem qt_eta : (q 818).Holds 0.818 := by convert holds_q 818 using 1; norm_num
private theorem qt_A : (q 11480).Holds 11.48 := by convert holds_q 11480 using 1; norm_num
private theorem qt_z : (q 2050).Holds 2.05 := by convert holds_q 2050 using 1; norm_num
private theorem qt_alpha : (q 520).Holds 0.52 := by convert holds_q 520 using 1; norm_num
private theorem qt_rem : (q 480).Holds 0.48 := by convert holds_q 480 using 1; norm_num
private theorem qt_loss : (q 1125).Holds (9/8) := by convert holds_q 1125 using 1; norm_num
private theorem qt_entropy : (q 810).Holds 0.81 := by convert holds_q 810 using 1; norm_num
private theorem qt_keep : (q 650).Holds 0.65 := by convert holds_q 650 using 1; norm_num

private theorem tall_from_bounds {F p z b s₀ : ℝ} {f ai di li ni hi si : I}
    {u w : List I} (hf : f.Holds F) (hF : 1 ≤ F) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (ha : ai.Holds (a F p z)) (hD : di.Holds (D p z)) (hL : li.Holds (L F p z))
    (hh : hi.Holds (h₂ p z)) (hN : ni.Holds (v li.lo - 0.81*h₂ p z))
    (hS : si.Holds s₀) (hs : s₀ ≤ s p z)
    (ha₁ : ai.low.ok = true) (hl₁ : li.low.ok = true) (hn₁ : ni.low.ok = true)
    (hd₁ : di.low.ok = true) (hkeep : (q 810*hi).lt (q 650*li.low) = true)
    (hc : envelope f ai.low di.low ni.low (q 250) si u = true)
    (hc' : envelope f ai.low di.low li.low (q 1000) si w = true) :
    0 < a F p z ∧ 0 < N F p z ∧ 0.81*h₂ p z < 0.65*L F p z ∧
    (let J := if b ≤ 1/4 then N F p z else L F p z
     max 0 (demand F (a F p z) (D p z*b) - J*cap (rate 0.173) b) ≤ s p z) := by
  obtain ⟨ha₀, hd₀, hn₀, hwN, he⟩ := envelope_sound hf ai.holds_low di.holds_low
    ni.holds_low qt_quarter hS hc
  obtain ⟨_, _, hl₀, hwL, he'⟩ := envelope_sound hf ai.holds_low di.holds_low
    li.holds_low qt_one hS hc'
  have hl := (hL hl₁).1
  have hn : v ni.lo ≤ N F p z := (hN hn₁).1.trans (sub_le_sub hl le_rfl)
  have hk := (qt_entropy.mul hh).lt (qt_keep.mul li.holds_low) hkeep
  exact ⟨ha₀.trans_le (ha ha₁).1, hn₀.trans_le hn,
    hk.trans_le (mul_le_mul_of_nonneg_left hl (by norm_num)),
    mid_tall_cell hF ha₀ hd₀ hn₀ hl₀ (ha ha₁).1 (hD hd₁).1 hn hl hwN hwL
      ((max_le he he').trans hs) hb⟩

/-- Every successful tall cell controls *all* of its physical parameters
and every bad-row proportion. No restriction on the proposed hints is needed. -/
theorem tall_sound {F z p b : ℝ} {f X₀ P : I} {h : List I}
    (hf : f.Holds F) (hx : X₀.Holds (x p z)) (hp : P.Holds p)
    (hF : 1 ≤ F) (hz : 2.05 ≤ z) (hp1 : 1 < p) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hc : tall f X₀ P h = true) :
    0 < a F p z ∧ 0 < N F p z ∧ 0.81*h₂ p z < 0.65*L F p z ∧
    (let J := if b ≤ 1/4 then N F p z else L F p z
     max 0 (demand F (a F p z) (D p z*b) - J*cap (rate 0.173) b) ≤ s p z) := by
  let one := q 1000
  let g := one - one/P
  let row := q 818*q 11480
  let r := (one/q 2050).cap (X₀.pow (one/P) (hint h 0) / row)
  let t := X₀ / row.pow P (hint h 1)
  let Xi := (one + t).pow g (hint h 2)
  let Yi := Xi / (one + X₀).pow g (hint h 3)
  let H := (Xi*r - t)/g
  let Ri := (one + one/X₀).pow (-g) (hint h 4)
  let H₂ := q 520*q 11480*(one-Ri)*Xi*r/g
  let ai := one-f*H
  let Li := one-q 1125*f*H
  let Ni := Li.low-q 810*H₂
  let Di := q 480*Xi+q 520*Yi
  let si := q 520/q 818*Xi*X₀.low / (one+X₀.low).pow g (hint h 5) - t
  change (X₀.pos && ai.low.ok && Li.low.ok && Ni.low.ok && Di.low.ok &&
    (q 810*H₂).lt (q 650*Li.low) &&
    envelope f ai.low Di.low Ni.low (q 250) si (h.drop 6) &&
    envelope f ai.low Di.low Li.low one si (h.drop 10)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hx₁, ha₁⟩, hl₁⟩, hn₁⟩, hd₁⟩, hkeep⟩, he⟩, he'⟩ := hc
  have hz₀ : 0 < z := by linarith only [hz]
  have hg : g.Holds (gamma p) := qt_one.sub (qt_one.div hp)
  have hrow : row.Holds (0.818*11.48) := qt_eta.mul qt_A
  have hr : r.Holds (1/z) := by
    rw [tall_inv_eq hp1 hz]
    exact (qt_one.div qt_z).cap ((hx.pow (qt_one.div hp) (hint h 0)).div hrow)
  have ht : t.Holds (tau p z) := by
    rw [tall_tau_eq hp1 hz₀]
    exact hx.div (hrow.pow hp (hint h 1))
  have hX : Xi.Holds (X p z) := (qt_one.add ht).pow hg (hint h 2)
  have hY : Yi.Holds (Y p z) := hX.div ((qt_one.add hx).pow hg (hint h 3))
  have hH : H.Holds (MidTall.h p z) := by
    rw [MidTall.h, div_eq_mul_one_div (X p z)]
    exact ((hX.mul hr).sub ht).div hg
  have hR : Ri.Holds (R p z) := (qt_one.add (qt_one.div hx)).pow hg.neg (hint h 4)
  have hH₂ : H₂.Holds (h₂ p z) := by
    rw [h₂, mul_comm (gamma p), ← div_div, div_eq_mul_one_div (0.52 * 11.48 * (1-R p z) * X p z)]
    exact ((((qt_alpha.mul qt_A).mul (qt_one.sub hR)).mul hX).mul hr).div hg
  have ha : ai.Holds (a F p z) := qt_one.sub (hf.mul hH)
  have hL : Li.Holds (L F p z) := qt_one.sub ((qt_loss.mul hf).mul hH)
  have hN : Ni.Holds (v Li.lo - 0.81*h₂ p z) := Li.holds_low.sub (qt_entropy.mul hH₂)
  have hD : Di.Holds (D p z) := (qt_rem.mul hX).add (qt_alpha.mul hY)
  have hS : si.Holds (0.52/0.818 * X p z * v X₀.lo / (1+v X₀.lo)^gamma p - tau p z) :=
    ((((qt_alpha.div qt_eta).mul hX).mul X₀.holds_low).div
      ((qt_one.add X₀.holds_low).pow hg (hint h 5))).sub ht
  have hx₀ : 0 < v X₀.lo := X₀.holds_low.pos hx₁
  have hok : X₀.ok = true := (Bool.and_eq_true _ _).mp hx₁ |>.1
  exact tall_from_bounds hf hF hb ha hD hL hH₂ hN hS
    (tall_s_lower hp1 hz₀ hx₀ (hx hok).1) ha₁ hl₁ hn₁ hd₁ hkeep he he'

end JointEntropy.Cert

