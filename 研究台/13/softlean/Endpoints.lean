/-
SPDX-License-Identifier: Apache-2.0
Bridge to the previous fixed and fractional prices, and direct forms of the
optimal response, fixed point, and independent-design deficit.
-/
import Failure

open Finset RankRead RankRead.Law
noncomputable section

namespace SoftPrice.System
variable {C X : Type} [Fintype C] [Fintype X] [DecidableEq X] (s : System C X)

/-- The interior solution uses the indicated powers at every positive record.
An optimal reference is the actual output marginal of this very channel. -/
theorem power_fixed_point {θ : ℝ} (hθ : θ < 1) {q : Law X} (hq : s.OptimalLaw θ q) :
    s.Optimal θ (s.power θ q hq.1) ∧
    ∀ x, ∑ c, s.w.mass c *
      (if x ∈ s.menu c then q.mass x ^ (1-θ)⁻¹ /
        (∑ y ∈ s.menu c, q.mass y ^ (1-θ)⁻¹) else 0) = q.mass x := by
  have h := s.fixed_point hθ.le hq
  rw [response,ite_eq_right hθ.ne] at h
  exact ⟨h.1,fun x => congrArg (fun p : Law X => p.mass x) h.2⟩

omit [DecidableEq X] in
/-- The θ=0 restricted norm is the total mass of the list. -/
theorem norm_zero (q : Law X) (c : C) :
    s.rowNorm 0 q c = ∑ x ∈ s.menu c, q.mass x := by
  simp [rowNorm,powerSum]

omit [Fintype C] in
theorem random_iff (r : Rows C X) :
    RandomRow r ↔ ¬ ∃ f : C → X, r = fun c => sure (f c) := by
  constructor
  · rintro ⟨c,x,hx,hl⟩ ⟨f,rfl⟩
    by_cases h : f c = x
    · simp [sure,h] at hl
    · simp [sure,h] at hx
  · intro hn
    by_contra h
    apply hn
    choose f hf using fun c => (r c).positive_atom
    refine ⟨f,?_⟩
    funext c
    have h1 : (r c).mass (f c) = 1 := le_antisymm (mass_one _ _)
      (le_of_not_gt fun he => h ⟨c,_,hf c,he⟩)
    have h0 : ∑ y ∈ univ.erase (f c), (r c).mass y = 0 := by
      have ht := sum_erase_add univ (r c).mass (mem_univ (f c))
      rw [h1,total] at ht
      linarith only [ht]
    ext y
    by_cases hy : f c = y
    · subst y
      simpa only [sure,ite_true] using h1
    have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => (r c).nonneg i)).mp h0 y
      (mem_erase.mpr ⟨Ne.symm hy,mem_univ _⟩)
    exact hz.trans (ite_eq_right hy).symm

theorem strict_block_price {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 1) (hgap : s.price θ < s.price 1)
    {N : ℕ} (hn : 0 < N) (hN : (s.rate θ)^N < θ) :
    (s.block N).price θ < N * s.price θ := by
  obtain ⟨r,hr⟩ := s.attained θ
  obtain ⟨_,he,hlt⟩ := s.uniform_failure h₀ h₁ hgap hn hN (fun _ => r) (fun _ => hr)
  exact hlt.trans_eq he

end SoftPrice.System

namespace RankRead.Model
variable {C : Type} [Fintype C] {n : ℕ} (m : Model C n) (hw : m.positive)

def soft : SoftPrice.System C (Fin n) := ⟨m.w,hw,m.menu,m.menu_ne⟩

theorem endpoint_zero : (m.soft hw).price 0 = m.F := by
  have he (r : C → Law (Fin n)) : (m.soft hw).cost 0 r = m.info r := by
    rw [SoftPrice.System.cost,sub_zero,one_mul]
    rfl
  unfold SoftPrice.System.price F values
  simp only [he]
  rfl

theorem endpoint_one : (m.soft hw).price 1 = m.M := by
  have he : {v : ℝ | ∃ f, (m.soft hw).legal f ∧ ((m.soft hw).w.push f).H = v} =
      m.fixedValues := by
    ext v
    simp only [SoftPrice.System.legal,soft,mem_menu,fixedValues,legal,cost]
  have h := (m.soft hw).fixed_endpoint
  rw [he] at h
  exact h.csInf_eq.symm

end RankRead.Model
