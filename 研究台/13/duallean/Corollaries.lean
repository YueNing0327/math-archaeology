/-
SPDX-License-Identifier: Apache-2.0
Concrete clock and inverse formulas collected in the notation of the text.
-/
import Unrestricted

open MeasureTheory Finset RankRead RankRead.Law
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n]

theorem log_sigma (z : Fin n → ℝ) (i : Fin n) :
    Real.log ((sigma z).mass i) = z i - psi z := Real.log_exp _

/-- The mean maximum and winner probability formulas use the same centered
product clock. The tie-breaking rule is measurable. -/
theorem max_winner (z : Fin n → ℝ) :
    (∫ ω, univ.sup' univ_nonempty (fun i => z i + G ω i) ∂clock n) = psi z ∧
    (∀ i, (clock n).real {ω | winner (sigma z) ω = i} = (sigma z).mass i) ∧
    ∀ ω i, z i + G ω i ≤ z (winner (sigma z) ω) + G ω (winner (sigma z) ω) := by
  have h (ω) (i) : z i + G ω i ≤ best (sigma z) (G ω) + psi z := by
    have he := best_ge (sigma z) (G ω) i (Real.exp_pos _)
    rw [log_sigma] at he
    linarith only [he]
  have hg (ω) : best (sigma z) (G ω) + psi z =
      z (winner (sigma z) ω) + G ω (winner (sigma z) ω) := by
    rw [(winner_exact _ _).2,log_sigma]
    ring
  have he (ω) : univ.sup' univ_nonempty (fun i => z i + G ω i) =
      best (sigma z) (G ω) + psi z := by
    apply le_antisymm ((sup'_le_iff _ _).mpr fun i _ => h ω i)
    rw [hg]
    exact le_sup' (fun i => z i + G ω i) (mem_univ (winner (sigma z) ω))
  refine ⟨?_,?_,fun ω i => (h ω i).trans_eq (hg ω)⟩
  · simp_rw [he]
    rw [integral_add (best_integrable _) (integrable_const _),integral_const,
      probReal_univ,one_smul,best_zero,zero_add]
  · let P : Partition n (Fin n) := ⟨winner (sigma z),winner_cell _⟩
    have hr := (P.winner_law (sigma z) id (fun _ => rfl)).1
    have hid : P.law.push id = P.law := by apply by_E; intro g; rw [E_push]; rfl
    exact fun i => congrArg (fun a : Law (Fin n) => a.mass i) (hid.symm.trans hr)

theorem positive_entropy (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i) (hn : 2 ≤ n) :
    0 < p.H := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have ht := sum_erase_add univ p.mass (mem_univ i)
  rw [p.total] at ht
  have hl : p.mass j ≤ ∑ x ∈ univ.erase i, p.mass x :=
    single_le_sum (fun x _ => p.nonneg x) (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
  have h₁ : p.mass i < 1 := by linarith only [hl,hp j,ht]
  have hle (x) : p.mass x ≤ 1 :=
    (single_le_sum (fun y _ => p.nonneg y) (mem_univ x)).trans p.total.le
  have he : p.H = p.E (fun x => -Real.log (p.mass x)) := by simp [H,E]
  rw [he]
  exact p.E_pos (fun x => neg_nonneg.mpr (Real.log_nonpos (p.nonneg _) (hle _))) (hp i)
    (neg_pos.mpr (Real.log_neg (hp i) h₁))

theorem every_positive_slope (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i)
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) :
    0 < deriv (Fp p) s ∧ deriv (Fp p) s < p.H ∧
    Jp p (deriv (Fp p) s) = s*deriv (Fp p) s - Fp p s ∧
    Jp p (deriv (Fp p) s) = p.H - deriv (Fp p) s⁻¹ := by
  have h := positive_entropy p hp hn
  have hd := interior_derivative p hp h hs
  exact ⟨hd.1,hd.2,equation_seven p hp h hs⟩

theorem unique_equation {t : ℝ} (ht : 0 < t) :
    ∃! s, s ∈ Set.Ioo (0:ℝ) 1 ∧ s * deriv Λinf s - Λinf s = t := by
  obtain ⟨s,⟨hs,he,_⟩,_⟩ := positive_slope ht
  exact ⟨s,⟨hs,he⟩,fun _ h => slope_price_strict.injOn h.1 hs (h.2.trans he.symm)⟩

end DualClock
