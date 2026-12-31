/-
SPDX-License-Identifier: Apache-2.0
Strict comparison with log Γ(1−s)−sγ for every finite alphabet.
-/
import SampleMean

open Filter MeasureTheory Finset RankRead RankRead.Law
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n]

theorem avg_log (s : ℝ) (ω : Sample n) :
    Real.log (avg n (expScore s) ω) = psi (logits 0 s ω) - Real.log n := by
  have h : 0 < ∑ i, expScore s (ω i) :=
    sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [avg,Real.log_mul (inv_pos.mpr (nat_pos n)).ne' h.ne',Real.log_inv]
  simp only [psi,expScore,logits,Pi.zero_apply,zero_add,G]
  ring

theorem Λ_integral (n : ℕ) [NeZero n] (s : ℝ) :
    Integrable (fun ω => Real.log (avg n (expScore s) ω)) (clock n) ∧
    (∫ ω, Real.log (avg n (expScore s) ω) ∂clock n) = Λ n s := by
  simp_rw [avg_log]
  refine ⟨(psi_integrable _ _).sub (integrable_const _),?_⟩
  rw [integral_sub (psi_integrable _ _) (integrable_const _),integral_const,probReal_univ,one_smul]
  rfl

theorem avg_exp_mean (n : ℕ) [NeZero n] {s : ℝ} (hs : s < 1) :
    (∫ ω, avg n (expScore s) ω ∂clock n) = mg s :=
  (avg_mean (score_int hs)).trans (mg_formula hs)

theorem upper_event {s : ℝ} (hs : 0 < s) {M : ℝ} (hM : 0 < M)
    {P : Sample n → Prop} (hp : ∀ᵐ ω ∂clock n, P ω) :
    ∃ ω : Sample n, M < avg n (expScore s) ω ∧ P ω := by
  let R := Real.log M / s + center
  have hbox : 0 < clock n (Set.univ.pi fun _ => Set.Ioi R) := by
    rw [clock,Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => ne_of_gt ?_)
    rw [← Set.compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,raw_cdf]
    exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr
      (neg_lt_zero.mpr (Real.exp_pos _))))
  obtain ⟨ω,hω,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbox.ne'
    (ae_restrict_of_ae hp)
  refine ⟨ω,?_,h⟩
  have hi (i : Fin n) : M < expScore s (ω i) := by
    have hh : R < ω i := hω i (Set.mem_univ _)
    have hl : Real.log M < s*(ω i-center) :=
      (div_lt_iff₀' hs).mp (lt_sub_iff_add_lt.mpr hh)
    exact (Real.exp_log hM).symm.trans_lt (Real.exp_lt_exp.mpr hl)
  have hsum := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => hi i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  exact (lt_inv_mul_iff₀ (nat_pos n)).mpr hsum

theorem strict_Jensen (n : ℕ) [NeZero n] {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    Λ n s < Λinf s := by
  let f := avg n (expScore s)
  let u := fun ω => Real.log (mg s) + (mg s)⁻¹ * f ω - 1
  let g := fun ω => u ω - Real.log (f ω)
  have hm := mg_pos h1
  have hf (ω) : 0 < f ω := avg_pos (fun _ => Real.exp_pos _) _
  have hlow (ω) : 0 ≤ g ω := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf ω) hm)
    rw [Real.log_div (hf _).ne' hm.ne',div_eq_inv_mul] at h
    unfold g u
    linarith only [h]
  have hi : Integrable f (clock n) := avg_int (score_int h1)
  have hu : Integrable u (clock n) :=
    ((integrable_const _).add (hi.const_mul _)).sub (integrable_const _)
  obtain ⟨hl,he⟩ := Λ_integral n s
  have hG : (∫ ω, g ω ∂clock n) = Λinf s - Λ n s := by
    have hsum : Integrable (fun ω => Real.log (mg s) + (mg s)⁻¹ * f ω) (clock n) :=
      (integrable_const _).add (hi.const_mul _)
    unfold g
    rw [integral_sub hu hl,he]
    unfold u
    rw [integral_sub hsum (integrable_const _),integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul,show (∫ ω, f ω ∂clock n) = mg s from avg_exp_mean n h1,
      inv_mul_cancel₀ hm.ne',integral_const,integral_const,
      probReal_univ,one_smul,one_smul,add_sub_cancel_right,log_mg h1]
  apply sub_pos.mp
  rw [← hG]
  refine lt_of_le_of_ne (integral_nonneg hlow) ?_
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg hlow (hu.sub hl)).mp hz.symm
  obtain ⟨ω,hω,heq⟩ := upper_event hs hm hzero
  change u ω - Real.log (f ω) = 0 at heq
  have h := Real.log_lt_sub_one_of_pos (div_pos (hf ω) hm)
    (ne_of_gt ((one_lt_div hm).mpr hω))
  rw [Real.log_div (hf _).ne' hm.ne',div_eq_inv_mul] at h
  unfold u at heq
  linarith only [h,heq]

end DualClock
