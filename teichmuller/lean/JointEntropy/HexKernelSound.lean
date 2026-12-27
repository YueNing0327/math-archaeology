import JointEntropy.HexKernelDefs
import JointEntropy.HexOptimum

/-! Soundness for one box of the six-dimensional height table. A
certified cutoff below the maximizer permits the sharper endpoint
estimate; otherwise the all-scale estimate remains available. -/
namespace JointEntropy.Hex.Check
open Set JointEntropy.Cert

private theorem q_one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem q_two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
private theorem q_end : (q 300).Holds 0.30 := by convert holds_q 300 using 1; norm_num

private theorem reward_chord {m c d u k : ℝ} (hm : m ∈ Icc (0:ℝ) 0.30)
    (h0 : k ≤ 2*(c*H u)) (h1 : k ≤ 2*((c-d*0.30)*H u + 0.30*(u*(1-u)))) :
    k ≤ 2*reward (c-d*m) m u := by
  unfold reward
  linarith only [mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hm.2),
    mul_le_mul_of_nonneg_right h1 hm.1]

theorem kernel_sound {old : Bool} {Q C D U P : Cert.I} {q c d u p y m : ℝ} {h : List Cert.I}
    (hQ : Q.Holds q) (hC : C.Holds c) (hd : D.Holds d) (hu : U.Holds u) (hp : P.Holds p)
    (hp1 : 1 < p) (hu' : u ∈ Ioo (0:ℝ) 1) (hy : 0 ≤ y) (hy' : q = 0 ∨ y ≤ q)
    (hm : m ∈ Icc (0:ℝ) 0.30) (hc : kernelTest old Q C D U P h = true) :
    effective old p y u ≤ 2*reward (c-d*m) m u := by
  let one := Cert.q 1000
  let γ := one-one/P
  let r := one-U
  let H₀ := (-U)*U.log (hint h 0)
  let J := U*r
  let X₀ := r.pow P (hint h 1)
  let cost := if old then γ*r*(one-X₀)
    else if Q.pos && ((one+Q)*r.pow (P/(one+γ)) (hint h 1)).le (one+Q*X₀) then
      r*((one+Q*X₀).pow (-γ) (hint h 2)-(one+Q).pow (-γ) (hint h 3))
    else
      let t := one-r.pow ((P-one)/(one+γ)) (hint h 1)
      r*(t*(t/(one-X₀)).pow γ (hint h 2))
  change (cost.le (Cert.q 2000*(C*H₀)) &&
    cost.le (Cert.q 2000*((C-D*Cert.q 300)*H₀+Cert.q 300*J))) = true at hc
  obtain ⟨hlo, hhi⟩ := (Bool.and_eq_true _ _).mp hc
  have h1 : one.Holds 1 := q_one
  have hg : γ.Holds (Grid.gamma p) := h1.sub (h1.div hp)
  have hr : r.Holds (1-u) := h1.sub hu
  have hr' : 1-u ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hu'.2, sub_lt_self _ hu'.1⟩
  have hx : X₀.Holds ((1-u)^p) := hr.pow hp (hint h 1)
  have hh : H₀.Holds (H u) := hu.neg.mul (hu.log (hint h 0))
  have hj : J.Holds (u*(1-u)) := hu.mul hr
  have hcost : ∃ k : ℝ, cost.Holds k ∧ effective old p y u ≤ k := by
    unfold cost effective
    split
    · exact ⟨kernel p u, (hg.mul hr).mul (h1.sub hx), le_rfl⟩
    split
    · rename_i htest
      obtain ⟨hpos, hcrit⟩ := (Bool.and_eq_true _ _).mp htest
      have hcap := hy'.resolve_left (hQ.pos hpos).ne'
      have hqx := h1.add (hQ.mul hx)
      have hc' := ((h1.add hQ).mul (hr.pow (hp.div (h1.add hg)) (hint h 1))).le hqx hcrit
      exact ⟨_, hr.mul ((hqx.pow hg.neg (hint h 2)).sub
        ((h1.add hQ).pow hg.neg (hint h 3))),
        mul_le_mul_of_nonneg_left (limited_power hp1 hr' hy hcap hc') hr'.1.le⟩
    · have ht := h1.sub (hr.pow ((hp.sub h1).div (h1.add hg)) (hint h 1))
      exact ⟨_, hr.mul (ht.mul ((ht.div (h1.sub hx)).pow hg (hint h 2))),
        mul_le_mul_of_nonneg_left (all_power hp1 hr' hy) hr'.1.le⟩
  obtain ⟨k, hk, hbound⟩ := hcost
  exact hbound.trans (reward_chord hm (hk.le (q_two.mul (hC.mul hh)) hlo)
    (hk.le (q_two.mul (((hC.sub (hd.mul q_end)).mul hh).add (q_end.mul hj))) hhi))

end JointEntropy.Hex.Check
