/-
SPDX-License-Identifier: Apache-2.0
Equation (2) for any finite alphabet, including unused labels. The same
uniform marginal suffices for both sharp approximations.
-/
import Uniform

open RankRead RankRead.Law SoftPrice
noncomputable section
namespace RankRead.Model
open DualClock
variable {C : Type} [Fintype C] {n : ℕ} [NeZero n] (m : Model C n)

omit [NeZero n] in
theorem noise_le : m.noise ≤ m.marginal.H := by
  have h : m.noise ≤ m.w.E (fun c => cross (m.row c) m.marginal) := by
    refine m.w.E_mono fun c hc => cross_lower ?_
    exact fun _ hx => mix_pos (q := m.row) hc hx
  refine h.trans (le_of_eq ?_)
  rw [H,marginal,E_mix]
  simp only [cross,E,mul_neg,Finset.sum_neg_distrib]

variable [DecidableEq C]

omit [NeZero n] in
theorem Hstar_nonneg : 0 ≤ m.Hstar := by
  have h := m.score_lower (test_zero _)
  simpa [earned,E] using h

theorem level_upper (s : ℝ) : m.Hstar + s*m.noise ≤ m.marginal.H + Λ n s := by
  have h : m.Hstar + s*m.noise - m.marginal.H ≤ Fp m.marginal s := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    unfold centered
    linarith only [m.clock_upper z s]
  linarith only [h,Fp_le_uniform m.marginal s]

theorem Hstar_cap : m.Hstar ≤ m.marginal.H := by
  simpa only [Λ_zero,zero_mul,add_zero] using m.level_upper 0

theorem swapped_upper {s : ℝ} (hs : 0 ≤ s) :
    m.noise + s*m.Hstar ≤ m.marginal.H + Λ n s := by
  obtain ⟨_,hp,hd,hb⟩ := m.swap_exact
  have h := m.swapped.level_upper s
  rw [hb,hp] at h
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hs)).trans h

omit [DecidableEq C] in
theorem label_cap : m.marginal.H ≤ (uniformLaw n).H := by
  rw [uniform_entropy]
  exact entropy_cap _

theorem finite_alphabet_bounds :
    Jp (uniformLaw n) m.noise ≤ m.marginal.H - m.Hstar ∧
    Jp (uniformLaw n) m.Hstar ≤ m.marginal.H - m.noise := by
  constructor
  · apply csSup_le (lines_ne _ _)
    rintro _ ⟨s,_,rfl⟩
    rw [Fp_uniform]
    linarith only [m.level_upper s]
  · apply csSup_le (lines_ne _ _)
    rintro _ ⟨s,hs,rfl⟩
    rw [Fp_uniform]
    linarith only [m.swapped_upper hs]

end RankRead.Model

namespace DualClock

def budgetCosts (n : ℕ) (t : ℝ) : Set ℝ :=
  {b | ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n),
    m.positive ∧ m.marginal.H - m.noise = t ∧ m.Hstar = b}

def budgetSavings (n : ℕ) (d : ℝ) : Set ℝ :=
  {b | ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n),
    m.positive ∧ m.noise = d ∧ m.marginal.H - m.Hstar = b}

variable (n : ℕ) [NeZero n]

theorem uniform_member {d : ℝ} (hd : d ∈ Set.Icc 0 (Real.log n)) :
    d ∈ Set.Icc 0 (uniformLaw n).H := by rwa [uniform_entropy]

theorem absolute_savings {d : ℝ} (hd : d ∈ Set.Icc 0 (Real.log n)) :
    IsGLB (budgetSavings n d) (Jp (uniformLaw n) d) := by
  have hd' := uniform_member n hd
  have hl := (fixed_marginal_duality (uniformLaw n) uniform_pos hd' hd').1
  refine ⟨?_,fun b hb => hl.2 ?_⟩
  · rintro _ ⟨C,hC,dC,m,_,rfl,rfl⟩
    exact m.finite_alphabet_bounds.1
  · rintro _ ⟨y,⟨C,hC,dC,m,hw,hp,he,rfl⟩,rfl⟩
    exact hb ⟨C,hC,dC,m,hw,he,by rw [hp]⟩

theorem absolute_costs {t : ℝ} (ht : t ∈ Set.Icc 0 (Real.log n)) :
    IsLUB (budgetCosts n t) (inverseBudget (uniformLaw n) t) := by
  have ht' := uniform_member n ht
  have hi := inverse_spec (uniformLaw n) uniform_pos ht'.1 ht'.2
  have hl := (fixed_marginal_duality (uniformLaw n) uniform_pos ht' ht').2.2.1
  refine ⟨?_,fun b hb => hl.2 ?_⟩
  · rintro _ ⟨C,hC,dC,m,_,he,rfl⟩
    apply ((Jp_strict (uniformLaw n) uniform_pos).le_iff_le
      ⟨m.Hstar_nonneg,m.Hstar_cap.trans m.label_cap⟩ hi.1).mp
    exact m.finite_alphabet_bounds.2.trans (he.trans hi.2.symm).le
  · rintro _ ⟨C,hC,dC,m,hw,_,he,rfl⟩
    exact hb ⟨C,hC,dC,m,hw,he,rfl⟩

/-- One uniform marginal is enough to achieve both extreme values in the
sense of suprema and infima, at every fixed budget. -/
theorem alphabet_duality {d t : ℝ} (hd : d ∈ Set.Icc 0 (Real.log n))
    (ht : t ∈ Set.Icc 0 (Real.log n)) :
    sSup (budgetCosts n t) = inverseBudget (uniformLaw n) t ∧
    sInf (budgetSavings n d) = Jp (uniformLaw n) d ∧
    Jp (uniformLaw n) (sSup (budgetCosts n t)) = t := by
  obtain ⟨C,hC,dC,m,hw,_,he,_⟩ :=
    finite_information_approximation (uniformLaw n) uniform_pos (uniform_member n ht) one_pos
  have hsup := (absolute_costs n ht).csSup_eq ⟨_,C,hC,dC,m,hw,he,rfl⟩
  obtain ⟨D,hD,dD,q,hq,_,hdq,_⟩ := exact_approximation (uniformLaw n)
    hd.1 (uniform_member n hd).2 one_pos
  exact ⟨hsup,(absolute_savings n hd).csInf_eq ⟨_,D,hD,dD,q,hq,hdq,rfl⟩,
    (congrArg (Jp (uniformLaw n)) hsup).trans
      (inverse_spec (uniformLaw n) uniform_pos ht.1 (uniform_member n ht).2).2⟩

end DualClock
