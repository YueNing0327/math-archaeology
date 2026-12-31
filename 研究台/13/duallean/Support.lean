/-
SPDX-License-Identifier: Apache-2.0
From arbitrary finite score certificates back to the exact continuous
support function. No partition with a stated accuracy is assumed.
-/
import ClockLedger
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter TopologicalSpace
open Finset RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n]

theorem sigma_continuous (i : Fin n) : Continuous (fun y => (sigma y).mass i) :=
  ((continuous_apply i).sub psi_continuous).rexp

theorem reward_in_law (z : Fin n → ℝ) (s : ℝ) (ω : Sample n) :
    Continuous (fun y => reward z s (sigma y) ω) := by
  have he (v : Fin n → ℝ) : Continuous (fun y => (sigma y).E v) :=
    continuous_finsetSum (f := fun i y => (sigma y).mass i * v i) univ fun i _ =>
      (sigma_continuous i).mul continuous_const
  have hh : Continuous (fun y : Fin n → ℝ => (sigma y).H) :=
    (continuous_finsetSum (f := fun i y => (sigma y).mass i * Real.log ((sigma y).mass i))
      univ fun i _ => Real.continuous_mul_log.comp (sigma_continuous i)).neg
  exact ((he z).add hh).add (continuous_const.mul (he (G ω)))

omit [NeZero n] in
theorem winner_flat {k : ℕ} [NeZero k] (v : Fin k → ℝ) (i : Fin k) :
    v i ≤ v (winner (flat (Fin k)) v) := by
  have hi : 0 < (flat (Fin k)).mass i := by
    change 0 < 1 / (Fintype.card (Fin k) : ℝ)
    positivity
  have h := best_ge _ v _ hi
  have he := (mem_filter.mp (min'_mem (ties _ _) (ties_ne (flat (Fin k)) v))).2
  rw [he] at h
  exact le_of_add_le_add_left h

def candidate (n : ℕ) [NeZero n] (i : ℕ) := sigma (denseSeq (Fin n → ℝ) i)

def selector (z : Fin n → ℝ) (s : ℝ) (k : ℕ) : Partition n (Fin (k+1)) where
  code ω := winner (flat (Fin (k+1))) (fun i => reward z s (candidate n i.val) ω)
  measurable i := by
    let v := fun (ω : Sample n) (j : Fin (k+1)) => reward z s (candidate n j.val) ω
    have hm : Measurable v := (continuous_pi (fun j : Fin (k+1) =>
      continuous_reward z s (candidate n j.val))).measurable
    exact hm (winner_cell (flat (Fin (k+1))) i)

def chosen (z : Fin n → ℝ) (s : ℝ) (k : ℕ) (ω : Sample n) :=
  reward z s (candidate n ((selector z s k).code ω).val) ω

theorem chosen_ge (z : Fin n → ℝ) (s : ℝ) {k i : ℕ} (hi : i ≤ k) (ω : Sample n) :
    reward z s (candidate n i) ω ≤ chosen z s k ω :=
  winner_flat (fun j : Fin (k+1) => reward z s (candidate n j.val) ω) ⟨i,Nat.lt_succ_of_le hi⟩

theorem chosen_le (z : Fin n → ℝ) (s : ℝ) (k : ℕ) (ω : Sample n) :
    chosen z s k ω ≤ psi (logits z s ω) := reward_le _ _ _ _

theorem chosen_limit (z : Fin n → ℝ) (s : ℝ) (ω : Sample n) :
    Tendsto (fun k => chosen z s k ω) atTop (𝓝 (psi (logits z s ω))) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    let S := {y : Fin n → ℝ | a < reward z s (sigma y) ω}
    have ho : IsOpen S := isOpen_lt continuous_const (reward_in_law z s ω)
    obtain ⟨i,hi⟩ := (denseRange_denseSeq _).exists_mem_open ho
      ⟨logits z s ω,ha.trans_eq (reward_sigma _ _ _).symm⟩
    exact (eventually_ge_atTop i).mono fun k hk => lt_of_lt_of_le hi (chosen_ge _ _ hk _)
  · exact fun a ha => Eventually.of_forall fun k => (chosen_le z s k ω).trans_lt ha

theorem integrated_limit (z : Fin n → ℝ) (s : ℝ) :
    Tendsto (fun k => ∫ ω, chosen z s k ω ∂clock n) atTop (𝓝 (ceiling z s)) := by
  let bound := fun ω => |psi (logits z s ω)| + |reward z s (candidate n 0) ω|
  refine tendsto_integral_of_dominated_convergence (f := fun ω => psi (logits z s ω)) bound ?_
    ((psi_integrable _ _).abs.add (reward_integrable _ _ _).abs) ?_
    (Eventually.of_forall (chosen_limit z s))
  · intro k
    exact ((selector z s k).aggregate (fun i => reward z s (candidate n i.val))
      (fun _ => reward_integrable _ _ _)).1.aestronglyMeasurable
  · intro k
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs,abs_le]
    unfold bound
    constructor
    · have hu := neg_le_abs (reward z s (candidate n 0) ω)
      have hv := chosen_ge z s (Nat.zero_le k) ω
      linarith only [hu,hv,abs_nonneg (psi (logits z s ω))]
    · exact (chosen_le z s k ω).trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (abs_nonneg _)))

/-- A bound on all finite valid scores bounds the exact continuous potential. -/
theorem all_scores (z : Fin n → ℝ) (s B : ℝ)
    (h : ∀ (C : Type) [Fintype C] [DecidableEq C] (m : Model C n) (Y : Scores C n),
      Test m.w Y → m.marginal.E z + m.noise + s*m.earned Y ≤ B) :
    ceiling z s ≤ B := by
  apply le_of_tendsto (integrated_limit z s)
  refine Eventually.of_forall fun k => ?_
  let P := selector z s k
  let q := fun i : Fin (k+1) => candidate n i.val
  exact (P.expected_reward q z s).le.trans (h _ (channel P.law q) P.score P.test)

/-- Exact support function of the finite entropy region. Both directions of
the bound retain the same label weights z. -/
theorem support_iff (z : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) (B : ℝ) :
    ceiling z s ≤ B ↔
    ∀ (C : Type) [Fintype C] [DecidableEq C] (m : Model C n), m.positive →
      m.marginal.E z + m.Hstar + s*m.noise ≤ B := by
  constructor
  · exact fun hb _ _ _ m _ => (m.clock_upper z s).trans hb
  · intro h
    refine all_scores z s B ?_
    intro C _ _ m Y hY
    obtain ⟨hw,hp,hd,hb⟩ := m.swap_exact
    have he := h _ m.swapped hw
    rw [hp,hb] at he
    exact (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ((m.score_lower hY).trans hd) hs)).trans he

theorem support_swapped (z : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) (B : ℝ) :
    ceiling z s ≤ B ↔
    ∀ (C : Type) [Fintype C] [DecidableEq C] (m : Model C n), m.positive →
      m.marginal.E z + m.noise + s*m.Hstar ≤ B := by
  rw [support_iff z hs]
  constructor
  · intro h C _ _ m _
    obtain ⟨hw,hp,hd,hb⟩ := m.swap_exact
    have he := h _ m.swapped hw
    rw [hp,hb] at he
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hs)).trans he
  · intro h C _ _ m _
    obtain ⟨hw,hp,hd,hb⟩ := m.swap_exact
    have he := h _ m.swapped hw
    rw [hp,hb] at he
    exact (add_le_add (add_le_add le_rfl hd) le_rfl).trans he

/-- The two-clock reciprocal identity. It follows from finite transposition
rather than a second integration over a product of continuous clocks. -/
theorem reciprocal (z : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    ceiling z s = s * ceiling (fun i => z i/s) s⁻¹ := by
  let y := fun i => z i / s
  have he (p : Law (Fin n)) : s * p.E y = p.E z := by
    rw [← E_mul]
    exact p.E_congr fun i => mul_div_cancel₀ _ hs.ne'
  apply le_antisymm
  · apply (support_iff z hs.le _).mpr
    intro C _ _ m hw
    have h := (support_swapped y (inv_pos.mpr hs).le _).mp le_rfl _ m hw
    have hg := mul_le_mul_of_nonneg_left h hs.le
    rw [mul_add,mul_add,he,← mul_assoc s s⁻¹,mul_inv_cancel₀ hs.ne',one_mul] at hg
    change _ ≤ s * ceiling y s⁻¹
    linarith only [hg]
  · rw [← le_div_iff₀' hs]
    apply (support_swapped y (inv_pos.mpr hs).le _).mpr
    intro C _ _ m hw
    apply (le_div_iff₀' hs).mpr
    rw [mul_add,mul_add,he,← mul_assoc s s⁻¹,mul_inv_cancel₀ hs.ne',one_mul]
    linarith only [m.clock_upper z s]

end DualClock
