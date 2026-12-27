import JointEntropy.NineCells
import JointEntropy.NineBridge
import JointEntropy.NineCheckEnv

/-! Dimension nine, finite tall cells. Lowering a changes *both* the
numerator and the weight of the log; the joint monotonicity of demand
justifies this step before either clipping regime is considered. -/
namespace JointEntropy.Nine.Check
open Set JointEntropy.Cert

private theorem qt_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem qt_quarter : (q 250).Holds (1/4) := by convert holds_q 250 using 1; norm_num
private theorem qt_eta : (q 770).Holds 0.77 := by convert holds_q 770 using 1; norm_num
private theorem qt_A : (q 12240).Holds 12.24 := by convert holds_q 12240 using 1; norm_num
private theorem qt_z : (q 2300).Holds 2.3 := by convert holds_q 2300 using 1; norm_num
private theorem qt_alpha : (q 415).Holds 0.415 := by convert holds_q 415 using 1; norm_num
private theorem qt_rem : (q 585).Holds 0.585 := by convert holds_q 585 using 1; norm_num
private theorem qt_loss : (q 1125).Holds (9/8) := by convert holds_q 1125 using 1; norm_num
private theorem qt_entropy : (q 841).Holds 0.841 := by convert holds_q 841 using 1; norm_num
private theorem qt_keep : (q 650).Holds 0.65 := by convert holds_q 650 using 1; norm_num

private theorem qt_F : (q 1506).Holds 1.506 := by convert holds_q 1506 using 1; norm_num

private theorem tall_entry {a a₀ d d₀ r r₀ b B : ℝ} (ha₀ : 0 < a₀) (hd₀ : 0 < d₀)
    (hr₀ : 0 < r₀) (hw : 2*r₀ < 1.506*(1+a₀))
    (ha : a₀ ≤ a) (hd : d₀ ≤ d) (hr : r₀ ≤ r) (hb : b ∈ Ioc (0:ℝ) B) (hB : B ≤ 1) :
    max 0 (demand 1.506 a (d*b) - r*cap rho b) ≤
      Nine.env (1+a₀) (1.506*(1+a₀)) a₀ d₀ r₀ B := by
  have hF : (1:ℝ) ≤ 1.506 := by norm_num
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
    (env_bound (by positivity) ha₀ hd₀ hr₀ hw hb hB)

private theorem tall_from_bounds {p z b s₀ : ℝ} {ai di li ni hi si : I}
    {u w : List I} (hp : 1 < p) (hz : 0 < z) (hb : b ∈ Ioc (0:ℝ) 1)
    (ha : ai.Holds (Tall.a 1.506 p z)) (hD : di.Holds (Tall.D p z))
    (hL : li.Holds (Tall.L 1.506 p z))
    (hh : hi.Holds (Tall.h₂ p z)) (hN : ni.Holds (v li.lo - 0.841*Tall.h₂ p z))
    (hS : si.Holds s₀) (hs : s₀ ≤ Tall.s p z)
    (ha₁ : ai.low.ok = true) (hl₁ : li.low.ok = true) (hn₁ : ni.low.ok = true)
    (hd₁ : di.low.ok = true) (hkeep : (q 841*hi).lt (q 650*li.low) = true)
    (hc : env (q 1000+ai.low) (q 1506*(q 1000+ai.low)) ai.low di.low
      ni.low (q 250) si u = true)
    (hc' : env (q 1000+ai.low) (q 1506*(q 1000+ai.low)) ai.low di.low
      li.low (q 1000) si w = true) : Large p z b := by
  have hu := qt_one.add ai.holds_low
  have hw := qt_F.mul hu
  obtain ⟨_, ha₀, hd₀, hn₀, hwN, he⟩ := env_sound hu hw ai.holds_low di.holds_low
    ni.holds_low qt_quarter hS hc
  obtain ⟨_, _, _, hl₀, hwL, he'⟩ := env_sound hu hw ai.holds_low di.holds_low
    li.holds_low qt_one hS hc'
  have hl := (hL hl₁).1
  have hn : v ni.lo ≤ Tall.N 1.506 p z := (hN hn₁).1.trans (sub_le_sub hl le_rfl)
  have hk := (qt_entropy.mul hh).lt (qt_keep.mul li.holds_low) hkeep
  obtain ⟨hh₁, hh₂, hd, hs'⟩ := coefficients_eq hp hz
  rw [Large, hh₁, hh₂, hd, hs']
  refine ⟨ha₀.trans_le (ha ha₁).1, hn₀.trans_le hn,
    hk.trans_le (mul_le_mul_of_nonneg_left hl (by norm_num)), ?_⟩
  split
  · rename_i hb'
    exact (tall_entry ha₀ hd₀ hn₀ hwN (ha ha₁).1 (hD hd₁).1 hn
      ⟨hb.1,hb'⟩ (by norm_num)).trans (he.trans hs)
  · exact (tall_entry ha₀ hd₀ hl₀ hwL (ha ha₁).1 (hD hd₁).1 hl hb le_rfl).trans (he'.trans hs)

/-- Each successful tall cell covers every physical parameter in it
and both proportions of displaced rows. -/
theorem tall_sound {z p b : ℝ} {X P : I} {h : List I}
    (hx : X.Holds (Tall.x p z)) (hp' : P.Holds p)
    (hz : 2.3 ≤ z) (hp : 1 < p) (hb : b ∈ Ioc (0:ℝ) 1)
    (hc : tall X P h = true) : Large p z b := by
  let one := q 1000
  let f := q 1506
  let g := one - one/P
  let row := q 770*q 12240
  let r := (one/q 2300).cap (X.pow (one/P) (hint h 0) / row)
  let t := X / row.pow P (hint h 1)
  let Xi := (one + t).pow g (hint h 2)
  let Yi := Xi / (one + X).pow g (hint h 3)
  let H := (Xi*r - t)/g
  let Ri := (one + one/X).pow (-g) (hint h 4)
  let H₂ := q 415*q 12240*(one-Ri)*Xi*r/g
  let ai := one-f*H
  let Li := one-q 1125*f*H
  let Ni := Li.low-q 841*H₂
  let Di := q 585*Xi+q 415*Yi
  let si := q 415/q 770*Xi*X.low / (one+X.low).pow g (hint h 5) - t
  change (X.pos && ai.low.ok && Li.low.ok && Ni.low.ok && Di.low.ok &&
    (q 841*H₂).lt (q 650*Li.low) &&
    env (one+ai.low.low) (f*(one+ai.low.low)) ai.low Di.low Ni.low (q 250) si (h.drop 6) &&
    env (one+ai.low.low) (f*(one+ai.low.low)) ai.low Di.low Li.low one si (h.drop 10)) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hx₁, ha₁⟩, hl₁⟩, hn₁⟩, hd₁⟩, hkeep⟩, he⟩, he'⟩ := hc
  have hz₀ : 0 < z := by linarith only [hz]
  have hg : g.Holds (Tall.gamma p) := qt_one.sub (qt_one.div hp')
  have hrow : row.Holds (0.77*12.24) := qt_eta.mul qt_A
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
      div_eq_mul_one_div (0.415 * 12.24 * (1-Tall.R p z) * Tall.X p z)]
    exact ((((qt_alpha.mul qt_A).mul (qt_one.sub hR)).mul hX).mul hr).div hg
  have ha : ai.Holds (Tall.a 1.506 p z) := qt_one.sub (qt_F.mul hH)
  have hL : Li.Holds (Tall.L 1.506 p z) := qt_one.sub ((qt_loss.mul qt_F).mul hH)
  have hN : Ni.Holds (v Li.lo - 0.841*Tall.h₂ p z) := Li.holds_low.sub (qt_entropy.mul hH₂)
  have hD : Di.Holds (Tall.D p z) := (qt_rem.mul hX).add (qt_alpha.mul hY)
  have hS : si.Holds (0.415/0.77 * Tall.X p z * v X.lo / (1+v X.lo)^Tall.gamma p - Tall.tau p z) :=
    ((((qt_alpha.div qt_eta).mul hX).mul X.holds_low).div
      ((qt_one.add X.holds_low).pow hg (hint h 5))).sub ht
  have hx₀ : 0 < v X.lo := X.holds_low.pos hx₁
  have hok : X.ok = true := (Bool.and_eq_true _ _).mp hx₁ |>.1
  exact tall_from_bounds hp hz₀ hb ha hD hL hH₂ hN hS
    (tall_s_lower hp hz₀ hx₀ (hx hok).1) ha₁ hl₁ hn₁ hd₁ hkeep he he'

end JointEntropy.Nine.Check
