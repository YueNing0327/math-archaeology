import JointEntropy.OctCells
import JointEntropy.OctBridge
import JointEntropy.NineCheckEnv

/-! Dimension eight, finite tall cells (eight.md §3). The full-range
envelope is charged at L; a separate endpoint inequality spends only N.
Both tests round a and 1+a together using monotonicity of demand. -/
namespace JointEntropy.Oct.Check
open Set JointEntropy.Cert
open JointEntropy.Nine.Check (logTwo env env_sound logTwo_holds)

private theorem qt_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem qt_eta : (q 695).Holds 0.695 := by convert holds_q 695 using 1; norm_num
private theorem qt_A : (q 11630).Holds 11.63 := by convert holds_q 11630 using 1; norm_num
private theorem qt_z : (q 2500).Holds 2.5 := by convert holds_q 2500 using 1; norm_num
private theorem qt_alpha : (q 550).Holds 0.55 := by convert holds_q 550 using 1; norm_num
private theorem qt_rem : (q 450).Holds 0.45 := by convert holds_q 450 using 1; norm_num
private theorem qt_loss : (q 1125).Holds (9/8) := by convert holds_q 1125 using 1; norm_num
private theorem qt_entropy : (q 890).Holds 0.89 := by convert holds_q 890 using 1; norm_num
private theorem qt_twelve : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num

private theorem qt_F : (q 1613).Holds 1.613 := by convert holds_q 1613 using 1; norm_num

private theorem tall_entry {a a₀ d d₀ r r₀ b B : ℝ} (ha₀ : 0 < a₀) (hd₀ : 0 < d₀)
    (hr₀ : 0 < r₀) (hw : 2*r₀ < 1.613*(1+a₀))
    (ha : a₀ ≤ a) (hd : d₀ ≤ d) (hr : r₀ ≤ r) (hb : b ∈ Ioc (0:ℝ) B) (hB : B ≤ 1) :
    max 0 (demand 1.613 a (d*b) - r*cap rho b) ≤
      Nine.env (1+a₀) (1.613*(1+a₀)) a₀ d₀ r₀ B := by
  have hF : (1:ℝ) ≤ 1.613 := by norm_num
  have hq := mul_nonneg hd₀.le hb.1.le
  have hcost := (demand_mono_q hF (ha₀.trans_le ha) hq
    (mul_le_mul_of_nonneg_right hd hb.1.le)).trans (demand_mono_a hF ha₀ ha hq)
  have hcap : 0 ≤ cap rho b := by
    have hρ : 0 < rho := by
      unfold rho
      exact one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
    exact le_min (mul_nonneg (one_div_nonneg.mpr hρ.le)
      (sub_nonneg.mpr (hb.2.trans hB))) (price_nonneg ⟨hb.1.le, hb.2.trans hB⟩)
  exact (max_le_max le_rfl (sub_le_sub hcost (mul_le_mul_of_nonneg_right hr hcap))).trans
    (Nine.env_bound (by positivity) ha₀ hd₀ hr₀ hw hb hB)

private theorem tall_from_bounds {p z b s₀ : ℝ} {ai di li ni si : I}
    {h : List I} (hp : 1 < p) (hz : 0 < z) (hb : b ∈ Ioc (0:ℝ) 1)
    (ha : ai.Holds (Tall.a 1.613 p z)) (hD : di.Holds (Tall.D p z))
    (hL : li.Holds (Tall.L 1.613 p z)) (hN : ni.Holds (v li.lo - 0.89*Tall.h₂ p z))
    (hS : si.Holds s₀) (hs : s₀ ≤ Tall.s p z)
    (ha₁ : ai.low.ok = true) (hl₁ : li.low.ok = true) (hn₁ : ni.low.ok = true)
    (hd₁ : di.low.ok = true) (hn₀ : ni.low.pos = true)
    (hendpoint : (q 1613*(q 1000+ai.low.low)*
      ((q 1000+ai.low.low)/ai.low).log (hint h 6)-q 12000*logTwo*ni.low).le si = true)
    (henv : env (q 1000+ai.low.low) (q 1613*(q 1000+ai.low.low)) ai.low di.low
      li.low (q 1000) si (h.drop 7) = true) : Large p z b := by
  have hu := qt_one.add ai.low.holds_low
  have hw := qt_F.mul hu
  obtain ⟨_, ha₀, hd₀, hl₀, hwL, he⟩ := env_sound hu hw ai.holds_low di.holds_low
    li.holds_low qt_one hS henv
  have hl := (hL hl₁).1
  have hn : v ni.lo ≤ Tall.N 1.613 p z := (hN hn₁).1.trans (sub_le_sub hl le_rfl)
  have ha' := (ha ha₁).1
  have ha₀' : 0 < v ai.lo := ha₀
  have hlog := (hu.div ai.holds_low).log (hint h 6)
  have hfee := (qt_twelve.mul logTwo_holds).mul ni.holds_low
  have hend : demand 1.613 (v ai.lo) 0 - A₀ * v ni.lo ≤ s₀ := by
    rw [demand, add_zero]
    exact ((hw.mul hlog).sub hfee).le hS hendpoint
  obtain ⟨hh₁, hh₂, hd, hs'⟩ := coefficients_eq hp hz
  rw [Large, hh₁, hh₂, hd, hs']
  refine ⟨ha₀'.trans_le ha', (ni.holds_low.pos hn₀).trans_le hn, ?_, ?_⟩
  · exact (tall_entry ha₀' hd₀ hl₀ hwL ha' (hD hd₁).1 hl hb le_rfl).trans (he.trans hs)
  · have hA : 0 ≤ A₀ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    exact (sub_le_sub (demand_mono_a (by norm_num : (1:ℝ) ≤ 1.613) ha₀' ha' le_rfl)
      (mul_le_mul_of_nonneg_left hn hA)).trans (hend.trans hs)

/-- Each successful tall cell covers every physical parameter in it
and every proportion of displaced rows. -/
theorem tall_sound {z p b : ℝ} {X P : I} {h : List I}
    (hx : X.Holds (Tall.x p z)) (hp' : P.Holds p)
    (hz : 2.5 ≤ z) (hp : 1 < p) (hb : b ∈ Ioc (0:ℝ) 1)
    (hc : tall X P h = true) : Large p z b := by
  let one := q 1000
  let f := q 1613
  let g := one - one/P
  let row := q 695*q 11630
  let r := (one/q 2500).cap (X.pow (one/P) (hint h 0) / row)
  let t := X / row.pow P (hint h 1)
  let Xi := (one + t).pow g (hint h 2)
  let Yi := Xi / (one + X).pow g (hint h 3)
  let H := (Xi*r - t)/g
  let Ri := (one + one/X).pow (-g) (hint h 4)
  let H₂ := q 550*q 11630*(one-Ri)*Xi*r/g
  let ai := one-f*H
  let Li := one-q 1125*f*H
  let Ni := Li.low-q 890*H₂
  let Di := q 450*Xi+q 550*Yi
  let si := q 550/q 695*Xi*X.low / (one+X.low).pow g (hint h 5) - t
  change (X.pos && ai.low.ok && Li.low.ok && Ni.low.ok && Di.low.ok &&
    Ni.low.pos && (f*(one+ai.low.low)*((one+ai.low.low)/ai.low).log (hint h 6)-
      q 12000*logTwo*Ni.low).le si &&
    env (one+ai.low.low) (f*(one+ai.low.low)) ai.low Di.low Li.low one si (h.drop 7)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hx₁, ha₁⟩, hl₁⟩, hn₁⟩, hd₁⟩, hn₀⟩, hendpoint⟩, henv⟩ := hc
  have hz₀ : 0 < z := by linarith only [hz]
  have hg : g.Holds (Tall.gamma p) := qt_one.sub (qt_one.div hp')
  have hrow : row.Holds (0.695*11.63) := qt_eta.mul qt_A
  have hr : r.Holds (1/z) := by
    rw [tall_z_inv hp hz]
    exact (qt_one.div qt_z).cap ((hx.pow (qt_one.div hp') (hint h 0)).div hrow)
  have ht : t.Holds (Tall.tau p z) := by
    rw [tall_tau_eq hp hz₀]
    exact hx.div (hrow.pow hp' (hint h 1))
  have hX : Xi.Holds (Tall.X p z) := (qt_one.add ht).pow hg (hint h 2)
  have hY : Yi.Holds (Tall.Y p z) := hX.div ((qt_one.add hx).pow hg (hint h 3))
  have hH : H.Holds (Tall.h p z) := by
    rw [Tall.h, div_eq_mul_one_div (Tall.X p z)]
    exact ((hX.mul hr).sub ht).div hg
  have hR : Ri.Holds (Tall.R p z) := (qt_one.add (qt_one.div hx)).pow hg.neg (hint h 4)
  have hH₂ : H₂.Holds (Tall.h₂ p z) := by
    rw [Tall.h₂, mul_comm (Tall.gamma p), ← div_div,
      div_eq_mul_one_div (0.55 * 11.63 * (1-Tall.R p z) * Tall.X p z)]
    exact ((((qt_alpha.mul qt_A).mul (qt_one.sub hR)).mul hX).mul hr).div hg
  have ha : ai.Holds (Tall.a 1.613 p z) := qt_one.sub (qt_F.mul hH)
  have hL : Li.Holds (Tall.L 1.613 p z) := qt_one.sub ((qt_loss.mul qt_F).mul hH)
  have hN : Ni.Holds (v Li.lo - 0.89*Tall.h₂ p z) := Li.holds_low.sub (qt_entropy.mul hH₂)
  have hD : Di.Holds (Tall.D p z) := (qt_rem.mul hX).add (qt_alpha.mul hY)
  have hS : si.Holds (0.55/0.695 * Tall.X p z * v X.lo / (1+v X.lo)^Tall.gamma p - Tall.tau p z) :=
    ((((qt_alpha.div qt_eta).mul hX).mul X.holds_low).div
      ((qt_one.add X.holds_low).pow hg (hint h 5))).sub ht
  have hx₀ : 0 < v X.lo := X.holds_low.pos hx₁
  have hok : X.ok = true := (Bool.and_eq_true _ _).mp hx₁ |>.1
  exact tall_from_bounds hp hz₀ hb ha hD hL hN hS
    (tall_s_lower hp hz₀ hx₀ (hx hok).1) ha₁ hl₁ hn₁ hd₁ hn₀ hendpoint henv

end JointEntropy.Oct.Check


