/-
SPDX-License-Identifier: Apache-2.0
Counting actual drops, not just witnesses. The rational coefficient uses
the phase multiplicities with the correct convention for critical ties.
-/
import RadiusStairs

open Filter Finset
noncomputable section
namespace RadiusPhase

def phaseWeight (β L : ℝ) (Q : ℕ) (keep : Prop) : ℚ :=
  (#(classes β L Q keep):ℚ) / Q

variable {β L κ : ℝ} {P Q : ℕ} {R : ℕ → ℝ} {D : ℕ → ℕ} {keep : Prop}

theorem phase_average (bp : 0 < β) (lp : 0 < L) (Q : ℕ) (keep : Prop) :
    phaseWeight β L Q keep =
      (∑ j ∈ range Q, (rounded keep (Int.fract (β*(j:ℝ)^2)+L):ℚ)) / Q := by
  rw [phaseWeight,phase_count bp lp,Nat.cast_sum]

theorem positive_weight (q : 0 < Q) (rat : β*Q = P)
    (l : 1/10 < β) (h : β < 1/8) (above : envelope β < L) (keep : Prop) :
    0 < (2:ℚ)/Q ∧ (2:ℚ)/Q ≤ phaseWeight β L Q keep := by
  exact ⟨by positivity,div_le_div_of_nonneg_right
    (by exact_mod_cast two_classes q rat l h above keep) (by positivity)⟩

theorem coefficient_eq (kp : 0 < κ) (bk : β = 1/κ^2) (L : ℝ) (Q : ℕ) (keep : Prop) :
    coefficient β L Q keep = κ * (phaseWeight β L Q keep:ℝ) := by
  have e : √β = κ⁻¹ := by rw [bk,one_div,← inv_pow,Real.sqrt_sq (inv_pos.mpr kp).le]
  unfold coefficient phaseWeight
  push_cast
  rw [e,← div_div,div_inv_eq_mul,mul_comm]

theorem match_window (kp : 0 < κ) (bk : β = 1/κ^2) (inv : Inverts D R) :
    ∃ T : ℕ, ∀ X Y : ℝ, T ≤ X → X ≤ Y →
      amount (Drops κ D) X Y = amount (HitClosed β R) X Y := by
  obtain ⟨T,t⟩ := eventually_atTop.mp (drop_iff kp bk inv)
  refine ⟨T,fun X Y hx xy => ?_⟩
  have a := (Nat.cast_nonneg T).trans hx
  have e : window (Drops κ D) X Y = window (HitClosed β R) X Y := by
    ext N
    rw [window_mem a xy,window_mem a xy]
    by_cases l : X < N
    · rw [t N (Nat.cast_le.mp (hx.trans l.le))]
    · simp [l]
  rw [amount,e,amount]

/-- Rational part of the integer-radius asymptotic. No condition on X/Y,
    and no hypothesis L < 1. The order function D does not include the
    irrelevant common additive constant (2 in the application). -/
theorem integer_radii (kp : 0 < κ) (bk : β = 1/κ^2) (q : 0 < Q) (rat : β*Q = P)
    (l : 1/10 < β) (h : β < 1/8) (above : envelope β < L)
    (ex : Expansion β L R) (endpt : Settles β L R keep) (inv : Inverts D R) :
    (0 < (2:ℚ)/Q ∧ (2:ℚ)/Q ≤ phaseWeight β L Q keep) ∧
    (∀ᶠ N in atTop, Drops κ D N → predicted κ N = D N + 1) ∧
    ∃ X₀ C : ℝ, 0 ≤ X₀ ∧ 0 ≤ C ∧ ∀ X Y : ℝ, X₀ ≤ X → X ≤ Y →
      |amount (Drops κ D) X Y - κ*(phaseWeight β L Q keep:ℝ)*(√Y-√X)| ≤ C := by
  have w := seed_window l h above
  obtain ⟨A,C,a,c,b⟩ := exact_count (by linarith only [l] : 0 < β)
    (w.1.trans w.2) q rat ex endpt
  obtain ⟨T,t⟩ := match_window kp bk inv
  refine ⟨positive_weight q rat l h above keep,single_step kp bk ex inv,
    max A (T:ℝ),C,a.trans (le_max_left _ _),c,?_⟩
  intro X Y hx xy
  rw [t X Y ((le_max_right _ _).trans hx) xy,← coefficient_eq kp bk]
  exact b X Y ((le_max_left _ _).trans hx) xy

/-- A convenient adapter when the real endpoint has the form
    βn²+L+r(n) with an explicit remainder sequence. -/
theorem remainder_adapter (β L : ℝ) (r : ℕ → ℝ)
    (small : Tendsto r atTop (nhds 0))
    (side : ∀ᶠ n in atTop, 0 ≤ r n ↔ keep) :
    let R := fun n : ℕ => β*(n:ℝ)^2 + L + r n
    Expansion β L R ∧ Settles β L R keep := by
  constructor
  · apply small.congr'
    exact Eventually.of_forall (fun _ => by ring)
  · filter_upwards [side] with n e
    rw [le_add_iff_nonneg_right,e]

end RadiusPhase
