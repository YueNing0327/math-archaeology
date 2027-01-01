/-
SPDX-License-Identifier: Apache-2.0
Uniform estimates over all intervals for one certified residue class.
The remaining residue classes can add further hits.
-/
import RadiusCounting

noncomputable section
namespace RadiusPhase

/-- A square translated by a nonnegative bounded phase is within a bounded
    number of grid steps in the square-root coordinate. -/
theorem quadratic_spacing {β c : ℝ} {Q j M : ℕ} {f : ℕ → ℕ} (bp : 0 < β)
    (q : 0 < Q) (cn : 0 ≤ c) (cb : c ≤ β*(M:ℝ)^2)
    (form : ∀ t, (f t:ℝ) = β*((j:ℝ)+Q*t)^2 + c) :
    Spaced f (Q*√β) (j+M) := by
  have a : 0 < (Q:ℝ)*√β := by positivity
  have sqr (z : ℝ) : (z*((Q:ℝ)*√β))^2 = β*(z*Q)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt bp.le]
    ring
  intro t
  constructor
  · rw [le_div_iff₀ a,Real.le_sqrt (by positivity) (Nat.cast_nonneg _),sqr,form]
    have h : (t:ℝ)*Q ≤ (j:ℝ)+Q*t := by rw [mul_comm]; exact le_add_of_nonneg_left (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) bp.le)
      (le_add_of_nonneg_right cn)
  · rw [div_le_iff₀ a,Real.sqrt_le_left (by positivity),sqr,form,Nat.cast_add]
    have qq : (1:ℝ) ≤ Q := Nat.one_le_cast.mpr q
    have u : (j:ℝ)+Q*t+M ≤ ((t:ℝ)+(j+M))*Q := by
      linarith only [mul_le_mul_of_nonneg_left qq (by positivity : (0:ℝ) ≤ j+M)]
    have s := pow_le_pow_left₀ (by positivity) u 2
    have z : ((j:ℝ)+Q*t)^2 + (M:ℝ)^2 ≤ ((t:ℝ)+(j+M))^2*Q^2 := by
      rw [← mul_pow]
      exact le_trans (by nlinarith only [show 0 ≤ ((j:ℝ)+Q*t)*M by positivity]) s
    rw [mul_pow]
    linarith only [cb,mul_le_mul_of_nonneg_left z bp.le]

variable {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ}

theorem seed_spacing (q : 0 < Q) (rat : β * Q = P) (l : 1/10 < β) (h : β < 1/8) :
    Spaced (radiusAt β P Q) (Q*√β) (seedIndex β+2) := by
  obtain ⟨p,b⟩ := phase_bounds l h
  have u := b.trans (min_le_left _ _)
  refine quadratic_spacing (by linarith only [l]) q p.le
    (by push_cast; linarith only [u,l]) ?_
  intro t
  rw [radius_eq rat,indexAt]
  push_cast
  rfl

/-- Uniform O(1) for the contribution from this single arithmetic progression
    of indices, allowing the two ends of the counting interval to move freely. -/
theorem progression_count (q : 0 < Q) (rat : β * Q = P)
    (l : 1/10 < β) (h : β < 1/8) (above : envelope β < L)
    (expansion : Expansion β L R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 0 ≤ X → X ≤ Y →
      |amount (selected (Hit β R) (radiusAt β P Q)) X Y -
        (√Y-√X)/(Q*√β)| ≤ C := by
  have bp : 0 < β := by linarith only [l]
  exact count_approx (by positivity) (radius_grows bp q rat).injective
    (seed_spacing q rat l h) (eventual_hit q rat l h above expansion)

/-- A lower estimate on *all* distinct integer radii in the open strip. -/
theorem window_lower (q : 0 < Q) (rat : β * Q = P)
    (l : 1/10 < β) (h : β < 1/8) (above : envelope β < L)
    (expansion : Expansion β L R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 0 ≤ X → X ≤ Y →
      (√Y-√X)/(Q*√β) - C ≤ amount (Hit β R) X Y := by
  obtain ⟨C,hC,e⟩ := progression_count q rat l h above expansion
  refine ⟨C,hC,?_⟩
  intro X Y hx xy
  have b := (abs_le.mp (e X Y hx xy)).1
  refine le_trans ?_ (amount_mono (A:=selected (Hit β R) (radiusAt β P Q))
    (fun _ h => h.1) X Y)
  linarith only [b]

/-- Any prescribed number of distinct integer witnesses occurs in every
    sufficiently long square-root interval, with one length threshold for all X. -/
theorem enough (rational : ∃ r : ℚ, (r:ℝ) = β)
    (l : 1/10 < β) (h : β < 1/8) (above : 11/8-10*β < L)
    (expansion : Expansion β L R) (M : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ X Y : ℝ, 0 ≤ X → X ≤ Y → D ≤ √Y-√X →
      M ≤ (window (Hit β R) X Y).card := by
  have bp : 0 < β := by linarith only [l]
  obtain ⟨P,Q,q,rat⟩ := ratio_data bp rational
  obtain ⟨C,hC,e⟩ := window_lower q rat l h ((below_original β).trans above) expansion
  have a : 0 < (Q:ℝ)*√β := by positivity
  refine ⟨((M:ℝ)+C+1)*(Q*√β),by positivity,?_⟩
  intro X Y hx xy large
  have u := (le_div_iff₀ a).mpr large
  apply (Nat.cast_le (α:=ℝ)).mp
  change (M:ℝ) ≤ amount _ X Y
  linarith only [u,e X Y hx xy]

end RadiusPhase
