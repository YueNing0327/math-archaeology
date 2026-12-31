/-
SPDX-License-Identifier: Apache-2.0
Exact continuous-clock upper bound and the excess decomposition. The clock
is the concrete product constructed in MaxStable, not an oracle.
-/
import ExactBudget

open MeasureTheory Finset RankRead RankRead.Law
noncomputable section
namespace DualClock
variable {n : ℕ} [NeZero n] {U : Type} [Fintype U]

def logits (z : Fin n → ℝ) (s : ℝ) (ω : Sample n) (i : Fin n) := z i + s*G ω i

def reward (z : Fin n → ℝ) (s : ℝ) (q : Law (Fin n)) (ω : Sample n) :=
  q.E z + q.H + s*q.E (G ω)

def ceiling (z : Fin n → ℝ) (s : ℝ) := ∫ ω, psi (logits z s ω) ∂clock n

theorem reward_identity (z : Fin n → ℝ) (s : ℝ) (q : Law (Fin n)) (ω : Sample n) :
    psi (logits z s ω) = reward z s q ω + kl q (logits z s ω) := by
  rw [gibbs q]
  unfold logits reward
  rw [E_add,E_mul]
  ring

theorem reward_le (z : Fin n → ℝ) (s : ℝ) (q : Law (Fin n)) (ω : Sample n) :
    reward z s q ω ≤ psi (logits z s ω) :=
  (le_add_of_nonneg_right (kl_nonneg _ _)).trans_eq (reward_identity z s q ω).symm

theorem reward_sigma (z : Fin n → ℝ) (s : ℝ) (ω : Sample n) :
    reward z s (sigma (logits z s ω)) ω = psi (logits z s ω) := by
  have h := reward_identity z s (sigma (logits z s ω)) ω
  rwa [(kl_zero _ _).mpr rfl,add_zero,eq_comm] at h

theorem psi_continuous : Continuous (psi (n := n)) := by
  unfold psi
  exact (continuous_finsetSum _ fun i _ => (continuous_apply i).rexp).log
    (fun _ => (sum_pos (fun i _ => Real.exp_pos _) univ_nonempty).ne')

omit [NeZero n] in
theorem abs_mean (q : Law (Fin n)) (z : Fin n → ℝ) : |q.E z| ≤ ∑ i, |z i| := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (q.nonneg i)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((single_le_sum (fun x _ => q.nonneg x) (mem_univ i)).trans q.total.le)

theorem psi_bound (z : Fin n → ℝ) : |psi z| ≤ (∑ i, |z i|) + Real.log n := by
  have he := gibbs (sigma z) z
  rw [(kl_zero _ _).mpr rfl,add_zero] at he
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (abs_mean _ _)
    ((abs_of_nonneg (sigma z).H_nonneg).le.trans (entropy_cap _)))

omit [NeZero n] in
theorem logits_continuous (z : Fin n → ℝ) (s : ℝ) : Continuous (logits z s) :=
  continuous_pi fun i => continuous_const.add
    (continuous_const.mul ((continuous_apply i).sub continuous_const))

theorem psi_integrable (z : Fin n → ℝ) (s : ℝ) :
    Integrable (fun ω => psi (logits z s ω)) (clock n) := by
  have hi : Integrable (fun ω => (∑ i, |logits z s ω i|) + Real.log n) (clock n) :=
    (integrable_finsetSum _ (fun i _ =>
      ((integrable_const (z i)).add ((G_int i).const_mul s)).abs)).add (integrable_const _)
  exact hi.mono' (psi_continuous.comp (logits_continuous z s)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact psi_bound _)

omit [NeZero n] in
theorem continuous_reward (z : Fin n → ℝ) (s : ℝ) (q : Law (Fin n)) :
    Continuous (reward z s q) := by
  unfold reward E G
  exact continuous_const.add (continuous_const.mul
    (continuous_finsetSum (f := fun i (ω : Sample n) => q.mass i * (ω i-center)) univ
      fun i _ => continuous_const.mul
      ((continuous_apply i).sub continuous_const)))

omit [NeZero n] in
theorem reward_integrable (z : Fin n → ℝ) (s : ℝ) (q : Law (Fin n)) :
    Integrable (reward z s q) (clock n) :=
  (integrable_const (q.E z + q.H)).add
    ((integrable_finsetSum (f := fun i (ω : Sample n) => q.mass i * G ω i) univ
      fun i _ => (G_int i).const_mul (q.mass i)).const_mul s)

namespace Partition
variable (P : Partition n U)

omit [NeZero n] in
theorem score_kernel (q : U → Law (Fin n)) :
    (∫ ω, (q (P.code ω)).E (G ω) ∂clock n) = P.law.E (fun u => (q u).E (P.score u)) := by
  have hi (u) : Integrable (fun ω => (q u).E (G ω)) (clock n) :=
    integrable_finsetSum _ fun i _ => (G_int i).const_mul _
  rw [(P.aggregate (fun u ω => (q u).E (G ω)) hi).2]
  refine sum_congr rfl fun u _ => ?_
  unfold E
  rw [mul_sum,integral_finsetSum univ (fun i _ =>
    ((G_int i).const_mul ((q u).mass i)).integrableOn)]
  exact sum_congr rfl fun i _ => by
    rw [integral_const_mul,mul_left_comm (P.law.mass u),P.mass_score]

omit [NeZero n] in
theorem expected_reward (q : U → Law (Fin n)) (z : Fin n → ℝ) (s : ℝ) :
    (∫ ω, reward z s (q (P.code ω)) ω ∂clock n) =
      (P.law.mix q).E z + P.law.E (fun u => (q u).H) +
      s * P.law.E (fun u => (q u).E (P.score u)) := by
  have hc := integral_fibres (clock n) P.code P.measurable (fun u => (q u).E z + (q u).H)
  have hi (u) : Integrable (fun ω => (q u).E (G ω)) (clock n) :=
    integrable_finsetSum _ fun i _ => (G_int i).const_mul _
  have hg := (P.aggregate (fun u ω => (q u).E (G ω)) hi).1
  rw [E_mix,← E_add]
  unfold reward
  rw [integral_add hc.1 (hg.const_mul s),integral_const_mul,score_kernel,hc.2]
  rfl

def excess (q : U → Law (Fin n)) (z : Fin n → ℝ) (s : ℝ) :=
  ∫ ω, kl (q (P.code ω)) (logits z s ω) ∂clock n

theorem integrable_excess (q : U → Law (Fin n)) (z : Fin n → ℝ) (s : ℝ) :
    Integrable (fun ω => kl (q (P.code ω)) (logits z s ω)) (clock n) := by
  have hr := (P.aggregate (fun u => reward z s (q u)) (fun _ => reward_integrable _ _ _)).1
  have hi := (psi_integrable z s).sub hr
  exact hi.congr <| Filter.Eventually.of_forall fun ω => by
    dsimp only [Pi.sub_apply]
    rw [reward_identity _ _ (q (P.code ω)),add_sub_cancel_left]

omit [Fintype U] in
theorem excess_nonneg (q : U → Law (Fin n)) (z : Fin n → ℝ) (s : ℝ) :
    0 ≤ P.excess q z s := integral_nonneg fun _ => kl_nonneg _ _

theorem ledger (q : U → Law (Fin n)) (z : Fin n → ℝ) (s : ℝ) :
    ceiling z s = (P.law.mix q).E z + P.law.E (fun u => (q u).H) +
      s*P.law.E (fun u => (q u).E (P.score u)) + P.excess q z s := by
  have hr := (P.aggregate (fun u => reward z s (q u)) (fun _ => reward_integrable _ _ _)).1
  rw [← P.expected_reward q z s,excess,← integral_add hr (P.integrable_excess q z s)]
  exact integral_congr_ae <| Filter.Eventually.of_forall fun ω =>
    reward_identity _ _ (q (P.code ω)) _

end Partition
end DualClock

namespace RankRead.Model
open DualClock
variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} [NeZero n] (m : Model C n)

/-- Equation (8), before minimization over z, with both remainders kept. -/
theorem clock_ledger (z : Fin n → ℝ) (s : ℝ) :
    let P := assignment m.row
    let q := output m.w (fun f : C → Fin n => f)
    ceiling z s - m.marginal.E z - s*m.noise - m.Hstar =
      (P.law.E (fun f => (q f).H) - m.Hstar) + P.excess q z s ∧
    0 ≤ P.law.E (fun f => (q f).H) - m.Hstar ∧ 0 ≤ P.excess q z s := by
  let P := assignment m.row
  let q := output m.w (fun f : C → Fin n => f)
  have hg : P.law.E (fun u => (q u).E (P.score u)) = m.noise :=
    m.saturation_identity m.canonical_saturated
  have hm : P.law.mix q = m.marginal := m.shift_marginal m.canonical_saturated.1
  have h := P.ledger q z s
  rw [hg,hm] at h
  refine ⟨?_,sub_nonneg.mpr (m.Hstar_le_seed _ _ m.canonical_saturated.1),P.excess_nonneg _ _ _⟩
  change _ = (P.law.E (fun f => (q f).H) - m.Hstar) + P.excess q z s
  linarith only [h]

theorem clock_upper (z : Fin n → ℝ) (s : ℝ) :
    m.marginal.E z + m.Hstar + s*m.noise ≤ ceiling z s := by
  obtain ⟨h,h₁,h₂⟩ := m.clock_ledger z s
  linarith only [h,h₁,h₂]

end RankRead.Model
