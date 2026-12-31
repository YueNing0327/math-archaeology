/-
SPDX-License-Identifier: Apache-2.0
Row-wise logarithmic comparison, including exact equality on the boundary
of the simplex. No logarithm at a missing support point is used.
-/
import SoftChannel

open Finset RankRead RankRead.Law
noncomputable section
namespace SoftPrice

variable {X : Type} [Fintype X]

def Dominates (q p : Law X) := ∀ x, 0 < p.mass x → 0 < q.mass x

def cross (p q : Law X) := -p.E (fun x => Real.log (q.mass x))

theorem cross_self (p : Law X) : cross p p = p.H := rfl

theorem cross_lower {p q : Law X} (hs : Dominates q p) : p.H ≤ cross p q := by
  have h := p.log_score q.mass q.nonneg hs
  rw [q.total,sub_self] at h
  exact neg_le_neg (sub_nonpos.mp h)

theorem cross_equal {p q : Law X} (hs : Dominates q p) :
    p.H = cross p q ↔ p = q := by
  refine ⟨fun he => ?_,fun he => he ▸ rfl⟩
  by_contra hne
  have hex : ∃ x, p.mass x ≠ q.mass x := by
    by_contra! h
    exact hne (Law.ext (funext h))
  let d := fun x => p.mass x * Real.log (q.mass x) - p.mass x * Real.log (p.mass x)
  let e := fun x => q.mass x - p.mass x
  have strict (x) (hx : p.mass x ≠ q.mass x) : d x < e x := by
    unfold d e
    rcases (p.nonneg x).eq_or_lt with hz|hp
    · have hq : 0 < q.mass x := lt_of_le_of_ne (q.nonneg x) (hz ▸ hx)
      simpa only [← hz,zero_mul,sub_zero] using hq
    have hq := hs x hp
    have h : q.mass x / p.mass x ≠ 1 :=
      fun hh => hx ((div_eq_one_iff_eq hp.ne').mp hh).symm
    have hlt := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hq hp) h) hp
    rwa [Real.log_div hq.ne' hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at hlt
  have hn (x) (_ : x ∈ univ) : d x ≤ e x := by
    by_cases h : p.mass x = q.mass x
    · simp [d,e,h]
    · exact (strict x h).le
  obtain ⟨x,hx⟩ := hex
  have hlt := sum_lt_sum hn ⟨x,mem_univ _,strict x hx⟩
  simp only [d,e,sum_sub_distrib,total] at hlt
  unfold H cross E at he
  linarith only [he,hlt]

variable [DecidableEq X] {ε : ℝ} {A : Finset X} {p q : Law X}

def Hits (q : Law X) (A : Finset X) := ∃ x ∈ A, 0 < q.mass x

def powerSum (ε : ℝ) (q : Law X) (A : Finset X) :=
  ∑ x ∈ A, q.mass x ^ ε⁻¹

omit [DecidableEq X] in
theorem powerSum_pos (ε : ℝ) (h : Hits q A) : 0 < powerSum ε q A := by
  obtain ⟨x,hx,hp⟩ := h
  exact sum_pos' (fun y _ => Real.rpow_nonneg (q.nonneg y) _)
    ⟨x,hx,Real.rpow_pos_of_pos hp _⟩

/-- The normalized restriction of the power q^(1/ε) to one list. -/
def powerRow (ε : ℝ) (q : Law X) (A : Finset X) (h : Hits q A) : Law X where
  mass x := if x ∈ A then q.mass x ^ ε⁻¹ / powerSum ε q A else 0
  nonneg x := by
    split
    · exact div_nonneg (Real.rpow_nonneg (q.nonneg _) _) (powerSum_pos _ h).le
    · exact le_rfl
  total := by
    rw [sum_ite_mem,univ_inter]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ (powerSum_pos _ h).ne'

theorem power_allowed (ε : ℝ) (h : Hits q A) {x : X} (hx : 0 < (powerRow ε q A h).mass x) :
    x ∈ A := by
  by_contra he
  simp only [powerRow,ite_eq_right he,lt_self_iff_false] at hx

theorem power_dom (he : 0 < ε) (h : Hits q A) : Dominates q (powerRow ε q A h) := by
  intro x hx
  rcases (q.nonneg x).eq_or_lt with hz|hp
  · have hm := power_allowed _ h hx
    simp only [powerRow,ite_eq_left hm,← hz,Real.zero_rpow (inv_pos.mpr he).ne',
      zero_div,lt_self_iff_false] at hx
  · exact hp

/-- Gibbs' inequality after a change of reference. Its equality clause is
essential for obtaining the power formula for every optimal channel. -/
theorem row_optimum (he : 0 < ε) (ha : Hits q A)
    (hp : ∀ x, 0 < p.mass x → x ∈ A) (hs : Dominates q p) :
    -ε * Real.log (powerSum ε q A) ≤ cross p q - ε*p.H ∧
    (cross p q - ε*p.H = -ε * Real.log (powerSum ε q A) ↔ p = powerRow ε q A ha) := by
  let v := powerRow ε q A ha
  have hv : Dominates v p := by
    intro x hx
    simp only [v,powerRow,ite_eq_left (hp x hx)]
    exact div_pos (Real.rpow_pos_of_pos (hs x hx) _) (powerSum_pos _ ha)
  have hlog : cross p v = ε⁻¹ * cross p q + Real.log (powerSum ε q A) := by
    have hq : p.E (fun x => Real.log (v.mass x)) =
        p.E (fun x => ε⁻¹ * Real.log (q.mass x) - Real.log (powerSum ε q A)) := by
      refine p.E_support fun x hx => ?_
      simp only [v,powerRow,ite_eq_left (hp x hx),Real.log_div
        (Real.rpow_pos_of_pos (hs x hx) ε⁻¹).ne' (powerSum_pos _ ha).ne',Real.log_rpow (hs x hx)]
    rw [cross,hq,E_sub,E_const,E_mul,cross]
    ring
  have heq : cross p q - ε*p.H = -ε * Real.log (powerSum ε q A) + ε*(cross p v - p.H) := by
    rw [hlog]
    field_simp
    ring
  rw [heq]
  have hlu := cross_lower hv
  refine ⟨le_add_of_nonneg_right (mul_nonneg he.le (sub_nonneg.mpr hlu)),?_⟩
  rw [add_eq_left,mul_eq_zero,or_iff_right he.ne',sub_eq_zero,eq_comm]
  exact cross_equal hv

end SoftPrice
