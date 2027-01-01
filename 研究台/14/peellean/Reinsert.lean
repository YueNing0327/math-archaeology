/-
SPDX-License-Identifier: Apache-2.0
Reinsert the common pieces under the residual law rather than the product
law. One shared-mass log-sum inequality controls both divergences.
-/
import Extraction

open Finset
noncomputable section
namespace Peel
namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

def star : Table I X := fun i c => B.keep i c + B.peeled i * B.rho c

theorem star_fits : B.Fits B.star := by
  constructor
  · exact fun i c => add_nonneg (B.keep_nonneg _ _)
      (mul_nonneg (B.peeled_nonneg i) (B.rho_nonneg c))
  · intro i
    simp only [star,sum_add_distrib,← mul_sum,B.kept_mass,B.rho_total,mul_one,sub_add_cancel]
  · intro i j g
    simp only [star,keep,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,B.feasible.test i j g,B.rho_axes j g,B.nu_axes j g,sub_add_cancel]

theorem star_column : column B.star = B.rho := by
  ext c
  simp only [column,star,keep,sum_add_distrib,sum_sub_distrib, ← sum_mul]
  change B.u c - B.eps * B.nu c + B.eps * B.rho c = B.rho c
  rw [B.mix]
  ring

theorem restore (i : I) (c : Cells X) :
    B.keep i c + B.peeled i * B.nu c = B.Q i c := sub_add_cancel _ _

theorem row_kl (i : I) (c : Cells X) :
    term (B.star i c) (B.Q i c) ≤ B.peeled i * term (B.rho c) (B.nu c) := by
  rw [← B.restore i c, ← term_scale _ _ _ (fun _ => (B.nu_pos c).ne')]
  exact common_logsum (mul_nonneg (B.peeled_nonneg i) (B.rho_nonneg c))
    (mul_nonneg (B.peeled_nonneg i) (B.nu_pos c).le) (B.keep_nonneg i c)
    fun h => mul_pos (lt_of_le_of_ne (B.peeled_nonneg i) (left_ne_zero_of_mul h.ne').symm)
      (B.nu_pos c)

theorem total_kl :
    (∑ i, divg (B.star i) (B.Q i)) ≤ B.eps * divg B.rho B.nu := by
  rw [eps,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [divg,divg,mul_sum]
  exact sum_le_sum fun c _ => B.row_kl i c

def FlatOnChange : Prop :=
  ∀ i, 0 < B.peeled i → ∀ c, B.rho c ≠ B.nu c → B.Q i c = B.peeled i * B.nu c

theorem flat_iff_kl :
    B.FlatOnChange ↔ (∑ i, divg (B.star i) (B.Q i)) = B.eps * divg B.rho B.nu := by
  have each (i : I) : divg (B.star i) (B.Q i) ≤ B.peeled i * divg B.rho B.nu := by
    rw [divg,divg,mul_sum]
    exact sum_le_sum fun c _ => B.row_kl i c
  rw [eps,sum_mul,sum_eq_sum_iff_of_le (fun i _ => each i)]
  constructor
  · intro g i _
    rw [divg,divg,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rcases (B.peeled_nonneg i).eq_or_lt with z|p
    · simp [star,keep,← z]
    by_cases t : B.rho c = B.nu c
    · simp [star,t,B.restore]
    · have q := g i p c t
      simp only [star,keep,q,sub_self,zero_add]
      exact term_scale _ _ _ (fun _ => (B.nu_pos c).ne')
  · intro g i p c h
    have t := g i (mem_univ i)
    rw [divg,divg,mul_sum] at t
    have s := (sum_eq_sum_iff_of_le fun x _ => B.row_kl i x).mp t c (mem_univ _)
    by_contra no
    have k : 0 < B.keep i c :=
      lt_of_le_of_ne (B.keep_nonneg i c) (sub_ne_zero.mpr no).symm
    have z := common_strict (mul_nonneg p.le (B.rho_nonneg c)) (mul_pos p (B.nu_pos c))
      k (fun e => h (mul_left_cancel₀ p.ne' e))
    rw [B.restore,term_scale _ _ _ (fun _ => (B.nu_pos c).ne')] at z
    exact z.ne s

theorem lower_at_star :
    (1-B.eps) * divg B.rho B.nu ≤ conditional B.star - B.eta := by
  rw [ledger B.star_fits,B.star_column]
  linarith only [B.total_kl]

theorem star_exact :
    conditional B.star - B.eta = (1-B.eps) * divg B.rho B.nu ↔ B.FlatOnChange := by
  rw [B.flat_iff_kl,ledger B.star_fits,B.star_column]
  constructor <;> intro h <;> linarith only [h]

theorem column_kl (c : Cells X) :
    term (B.u c) (B.nu c) ≤ (1-B.eps) * term (B.rho c) (B.nu c) := by
  have a := sub_nonneg.mpr B.eps_range.2
  have p := (B.nu_pos c).le
  have t := common_logsum (mul_nonneg a (B.rho_nonneg c)) (mul_nonneg a p)
    (mul_nonneg B.eps_range.1 p) (fun h =>
      mul_pos (lt_of_le_of_ne a (left_ne_zero_of_mul h.ne').symm) (B.nu_pos c))
  rw [← B.mix, show B.eps * B.nu c + (1-B.eps) * B.nu c = B.nu c by ring,
    term_scale _ _ _ (fun _ => (B.nu_pos c).ne')] at t
  exact t

theorem original_lower : divg B.u B.nu ≤ (1-B.eps) * divg B.rho B.nu := by
  rw [divg,divg,mul_sum]
  exact sum_le_sum fun c _ => B.column_kl c

theorem original_strict (h : 0 < B.eps) (diff : B.u ≠ B.nu) :
    divg B.u B.nu < (1-B.eps) * divg B.rho B.nu := by
  have a := sub_pos.mpr (lt_of_le_of_ne B.eps_range.2 fun e => diff (B.u_full e))
  rw [divg,divg,mul_sum]
  apply sum_lt_sum (fun c _ => B.column_kl c)
  obtain ⟨c,hc⟩ := Function.ne_iff.mp diff
  have g : (1-B.eps) * B.rho c ≠ (1-B.eps) * B.nu c := by
    intro e
    exact hc (by rw [B.mix,e]; ring)
  have t := common_strict (mul_nonneg a.le (B.rho_nonneg c)) (mul_pos a (B.nu_pos c))
    (mul_pos h (B.nu_pos c)) g
  rw [← B.mix, show B.eps * B.nu c + (1-B.eps) * B.nu c = B.nu c by ring,
    term_scale _ _ _ (fun _ => (B.nu_pos c).ne')] at t
  exact ⟨c,mem_univ _,t⟩

end Model
end Peel
