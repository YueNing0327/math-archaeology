/-
SPDX-License-Identifier: Apache-2.0
The exact unlimited-alphabet statement (1) with strictly finite positive
models and exact mutual information. No infinite model is counted as feasible.
-/
import SlopeControl
import EverySlope

open Filter RankRead RankRead.Law
noncomputable section
namespace DualClock

def unlimited (t : ℝ) : Set ℝ :=
  {y | ∃ (n : ℕ) (_ : NeZero n), y ∈ budgetCosts n t}

theorem unlimited_ratio {t y : ℝ} (hy : y ∈ unlimited t) {s : ℝ} (hs : 0 < s) (h1 : s < 1) :
    y < ratio t s := by
  obtain ⟨n,hn,C,hC,dC,m,_,ht,rfl⟩ := hy
  have hg := m.swapped_upper hs.le
  exact (lt_div_iff₀' hs).mpr (by linarith only [ht,hg,strict_Jensen n hs h1])

theorem unlimited_upper {t y : ℝ} (hy : y ∈ unlimited t) : y ≤ boundary t := by
  apply le_csInf (candidates_ne _)
  rintro _ ⟨s,hs,rfl⟩
  exact (unlimited_ratio hy hs.1 hs.2).le

theorem unlimited_strict {t y : ℝ} (ht : 0 < t) (hy : y ∈ unlimited t) : y < boundary t := by
  obtain ⟨s,hs,he⟩ := boundary_attained ht
  exact (unlimited_ratio hy hs.1 hs.2).trans_eq he

theorem zero_feasible : (0:ℝ) ∈ unlimited 0 := by
  obtain ⟨C,hC,dC,m,hw,hp,hd,he⟩ := (endpoints (uniformLaw 1) uniform_pos).2
  exact ⟨1,inferInstance,C,hC,dC,m,hw,by rw [hp,hd,sub_self],he⟩

/-- Every sufficiently large alphabet admits a positive finite realization
with exactly the requested t, not just a sequence converging in t. -/
theorem unlimited_approximation {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C (n+1)),
        m.positive ∧ m.marginal = uniformLaw (n+1) ∧ m.marginal.H - m.noise = t ∧
        boundary t - ε < m.Hstar ∧ m.Hstar < boundary t := by
  let v := max 0 (boundary t - ε/2)
  have hv : 0 ≤ v := le_max_left _ _
  have hu : v < boundary t := max_lt (boundary_pos ht) (sub_lt_self _ (half_pos hε))
  have he : boundary t - ε < v :=
    lt_of_lt_of_le (by linarith only [hε] : boundary t - ε < boundary t - ε/2) (le_max_right _ _)
  filter_upwards [eventual_inverse ht hv hu] with n h
  obtain ⟨C,hC,dC,m,hw,hp,hI,hlo,_⟩ := finite_information_approximation (uniformLaw (n+1))
    uniform_pos ⟨ht.le,h.1⟩ (sub_pos.mpr he)
  exact ⟨C,hC,dC,m,hw,hp,hI,by linarith only [hlo,h.2],
    unlimited_strict ht ⟨n+1,inferInstance,C,hC,dC,m,hw,hI,rfl⟩⟩

theorem unlimited_approach {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∃ y ∈ unlimited t, boundary t - ε < y := by
  rcases ht.eq_or_lt with hz|hp
  · subst t
    exact ⟨0,zero_feasible,by rw [boundary_zero];linarith only [he]⟩
  obtain ⟨n,C,hC,dC,m,hw,_,hI,hlo,_⟩ := (unlimited_approximation hp he).exists
  exact ⟨_,⟨n+1,inferInstance,C,hC,dC,m,hw,hI,rfl⟩,hlo⟩

/-- Equation (1). The right side is an infimum over the open slope interval
(0,1); the value is the unique nonnegative inverse of the unrestricted J. -/
theorem unrestricted_duality {t : ℝ} (ht : 0 ≤ t) :
    IsLUB (unlimited t) (boundary t) ∧
    sSup (unlimited t) = sInf (candidates t) ∧
    0 ≤ sSup (unlimited t) ∧ J (sSup (unlimited t)) = t ∧
    (∀ v : ℝ, 0 ≤ v → J v = t → v = sSup (unlimited t)) := by
  have hl : IsLUB (unlimited t) (boundary t) := by
    refine ⟨fun _ hy => unlimited_upper hy,?_⟩
    intro b hb
    by_contra! h
    obtain ⟨y,hy,he⟩ := unlimited_approach ht (sub_pos.mpr h)
    rw [sub_sub_cancel] at he
    exact he.not_ge (hb hy)
  obtain ⟨y,hy,_⟩ := unlimited_approach ht one_pos
  rw [hl.csSup_eq ⟨y,hy⟩]
  exact ⟨hl,rfl,le_csInf (candidates_ne _) (candidate_lower ht),
    inverse_eq ht,fun _ hv he => inverse_unique ht hv he⟩

end DualClock
