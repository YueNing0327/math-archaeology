/-
SPDX-License-Identifier: Apache-2.0
Finite Gibbs comparison and strict nonattainment of the harmonic envelope.
-/
import Partition

open Finset Filter
noncomputable section
namespace HarmonicMenu
open RankRead RankRead.Law

variable {n : ℕ} [NeZero n]

theorem npos (n : ℕ) [NeZero n] : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)

/-- Finite Gibbs probabilities, on positions zero through n−1. -/
def thermal (n : ℕ) [NeZero n] (l : ℝ) : Law (Fin n) where
  mass i := term l i.val / part n l
  nonneg i := div_nonneg (term_pos _ _).le (part_pos (npos n) _).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul, Fin.sum_univ_eq_sum_range]
    exact mul_inv_cancel₀ (part_pos (npos n) l).ne'

def average (p : Law (Fin n)) := p.E (fun i => h i.val)

omit [NeZero n] in
theorem average_nonneg (p : Law (Fin n)) : 0 ≤ average p :=
  sum_nonneg (s := univ) fun (i : Fin n) _ => mul_nonneg (p.nonneg i) (h_nonneg i.val)

theorem thermal_score (p : Law (Fin n)) (l : ℝ) :
    p.E (fun i => Real.log ((thermal n l).mass i)) = -l * average p - Real.log (part n l) := by
  have he (i) : Real.log ((thermal n l).mass i) = -l * h i.val - Real.log (part n l) := by
    rw [thermal,Real.log_div (term_pos _ _).ne' (part_pos (npos n) _).ne',term,Real.log_exp]
  simp only [he,E_sub,E_mul,E_const,average]

theorem thermal_entropy (l : ℝ) :
    (thermal n l).H = l * average (thermal n l) + Real.log (part n l) := by
  rw [H,thermal_score]
  ring

theorem gibbs (p : Law (Fin n)) (l : ℝ) :
    p.H ≤ l * average p + Real.log (part n l) := by
  have hs := p.log_score (thermal n l).mass (thermal n l).nonneg
    (fun i _ => div_pos (term_pos _ _) (part_pos (npos n) _))
  rw [thermal_score,total] at hs
  rw [H]
  linarith only [hs]

/-- A uniform positive loss for every fixed finite alphabet when t > 0.
This does not assume that the infimum defining the envelope is attained. -/
theorem finite_strict {t M : ℝ} (ht : 0 < t)
    (hM : ∀ l : ℝ, 1 < l → M ≤ l*t + Real.log (part n l)) : M < envelope t := by
  let L := (M + 1) / t
  let δ := Real.log (1 + term L n / n)
  have hn : (0 : ℝ) < n := by exact_mod_cast npos n
  have hd : 0 < δ := Real.log_pos (lt_add_of_pos_right _ (div_pos (term_pos _ _) hn))
  refine lt_of_lt_of_le (lt_add_of_pos_right M (lt_min (by exact one_pos) hd))
    (lower_envelope ?_)
  intro l hl
  rcases le_total L l with hL|hL
  · have h : M+1 ≤ l*t := (div_le_iff₀ ht).mp hL
    exact (add_le_add le_rfl (min_le_left _ _)).trans
      (h.trans (le_add_of_nonneg_right (Real.log_nonneg (Z_one hl))))
  have hp := part_pos (npos n) l
  have hmul : part n l * (1 + term L n / n) ≤ Z l := by
    rw [mul_add,mul_one]
    refine le_trans ?_ (part_le_Z (n+1) hl)
    rw [part_step]
    refine add_le_add le_rfl (le_trans ?_ (term_anti hL _))
    exact (mul_le_mul_of_nonneg_right (part_le_card n (zero_le_one.trans hl.le))
      (div_pos (term_pos L n) hn).le).trans (mul_div_cancel₀ _ hn.ne').le
  have hplus : 0 < 1 + term L n / n := add_pos one_pos (div_pos (term_pos _ _) hn)
  have hlog := Real.log_le_log (mul_pos hp hplus) hmul
  rw [Real.log_mul hp.ne' hplus.ne'] at hlog
  have hadd : M + min 1 δ ≤ l*t + Real.log (part n l) + δ :=
    add_le_add (hM l hl) (min_le_right _ _)
  exact hadd.trans (by rw [add_assoc]; exact add_le_add le_rfl hlog)

theorem envelope_zero : envelope 0 = 0 := by
  let K := Z 2
  have hk : 0 < K := Z_pos one_lt_two
  refine le_antisymm (le_of_forall_pos_le_add ?_) (envelope_nonneg le_rfl)
  intro ε hε
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Real.tendsto_exp_neg_atTop_nhds_zero.eventually
      (gt_mem_nhds (div_pos hε hk)))).exists
  have hl : 1 < 2+r := by linarith
  have htail (j : ℕ) : term (2+r) (j+1) ≤ Real.exp (-r) * term 2 (j+1) := by
    have h1 : 1 ≤ h (j+1) := by
      have hle := h_strict.monotone (show 0+1 ≤ j+1 from Nat.succ_le_succ (Nat.zero_le j))
      simpa [h_step] using hle
    rw [term,term,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h1 hr.le]
  have hZ : Z (2+r) ≤ 1 + Real.exp (-r) * K := by
    rw [Z,(summable_term hl).tsum_eq_zero_add,term_zero]
    have hts := (summable_nat_add_iff 1).mpr (summable_term (l := 2) one_lt_two)
    have hs : (∑' j, term 2 (j+1)) ≤ K := by
      unfold K Z
      rw [(summable_term (l := 2) one_lt_two).tsum_eq_zero_add]
      exact le_add_of_nonneg_left (term_pos _ _).le
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le))
    rw [← tsum_mul_left]
    exact ((summable_nat_add_iff 1).mpr (summable_term hl)).tsum_le_tsum htail
      (hts.mul_left (Real.exp (-r)))
  have h' := Real.log_le_sub_one_of_pos (Z_pos hl)
  have he' : Real.exp (-r) * K < ε := (lt_div_iff₀ hk).mp he
  linarith only [hZ,h',he',envelope_le (t := 0) le_rfl hl]

end HarmonicMenu

namespace RankRead.Model
open HarmonicMenu Law
variable {C : Type} [Fintype C] {n : ℕ} [NeZero n] (m : Model C n)

theorem finite_bound (hw : m.positive) {l : ℝ} (hl : 0 ≤ l) :
    m.M ≤ l*m.F + Real.log (part n l) := by
  obtain ⟨q,hq,he,_⟩ := m.equation_three hw
  obtain ⟨p,f,hf,_,hcost⟩ := m.first_hit_order hw hq
  have h := gibbs ((m.w.push f).push p) l
  rw [H_perm,average,E_push,E_push] at h
  rw [he]
  exact (m.M_le hf).trans (h.trans (add_le_add (mul_le_mul_of_nonneg_left hcost hl) le_rfl))

theorem harmonic_upper (hw : m.positive) : m.M ≤ envelope m.F :=
  lower_envelope fun l hl => (m.finite_bound hw (zero_le_one.trans hl.le)).trans
    (add_le_add le_rfl (Real.log_le_log (part_pos (npos n) l) (part_le_Z n hl)))

theorem harmonic_strict (hw : m.positive) (hf : 0 < m.F) : m.M < envelope m.F :=
  finite_strict (n := n) hf fun _ hl => m.finite_bound hw (zero_le_one.trans hl.le)

end RankRead.Model
