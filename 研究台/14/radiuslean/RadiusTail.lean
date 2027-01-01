/-
SPDX-License-Identifier: Apache-2.0
A strict open strip survives any o(1) perturbation of its upper endpoint.
No recurrence, growth or monotonicity of the perturbation is required.
-/
import RadiusProgression
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Order.Basic

open Filter
open scoped Topology
noncomputable section
namespace RadiusPhase

def Expansion (β L : ℝ) (R : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => R n - β * (n:ℝ)^2 - L) atTop (𝓝 0)

def Hit (β : ℝ) (R : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ β * (n:ℝ)^2 < N ∧ (N:ℝ) < R n

/-- Reserve one fixed positive safety margin for both endpoints. -/
def margin (β L : ℝ) : ℝ := min (phase β) ((L - phase β)/2)

theorem index_tendsto (β : ℝ) {Q : ℕ} (q : 0 < Q) :
    Tendsto (indexAt β Q) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro t
  exact (Nat.le_mul_of_pos_left t q).trans (Nat.le_add_left _ _)

theorem margin_pos {β L : ℝ} (e : 0 < phase β ∧ phase β < L) : 0 < margin β L :=
  lt_min e.1 (half_pos (sub_pos.mpr e.2))

/-- The positive separation from both real endpoints is uniform on the tail. -/
theorem eventual_margin {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ}
    (q : 0 < Q) (rat : β * Q = P) (e : 0 < phase β ∧ phase β < L)
    (expansion : Expansion β L R) :
    ∀ᶠ t : ℕ in atTop,
      β*(indexAt β Q t:ℝ)^2 + margin β L ≤ (radiusAt β P Q t:ℝ) ∧
      (radiusAt β P Q t:ℝ) + margin β L < R (indexAt β Q t) := by
  have pos := margin_pos e
  have he := expansion.eventually (lt_mem_nhds (neg_neg_of_pos pos))
  filter_upwards [(index_tendsto β q).eventually he] with t ht
  change -margin β L < R (indexAt β Q t) - β*(indexAt β Q t:ℝ)^2 - L at ht
  rw [radius_eq rat]
  have a : margin β L ≤ (L-phase β)/2 := min_le_right _ _
  exact ⟨add_le_add le_rfl (min_le_left _ _),by linarith only [ht,a]⟩

theorem eventual_hit {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ}
    (q : 0 < Q) (rat : β * Q = P) (l : 1/10 < β) (h : β < 1/8)
    (above : envelope β < L) (expansion : Expansion β L R) :
    ∀ᶠ t : ℕ in atTop, Hit β R (radiusAt β P Q t) := by
  have e := seed_window l h above
  have p := margin_pos e
  filter_upwards [eventual_margin q rat e expansion] with t ht
  exact ⟨indexAt β Q t,index_positive _ _ _,(lt_add_of_pos_right _ p).trans_le ht.1,
    (lt_add_of_pos_right _ p).trans ht.2⟩

theorem infinitely_many {β L : ℝ} {P Q : ℕ} {R : ℕ → ℝ}
    (q : 0 < Q) (rat : β * Q = P) (l : 1/10 < β) (h : β < 1/8)
    (above : envelope β < L) (expansion : Expansion β L R) :
    Set.Infinite {N | Hit β R N} := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventual_hit q rat l h above expansion)
  have grow := radius_grows (by linarith only [l] : 0 < β) q rat
  let seq := fun t : ℕ => radiusAt β P Q (T+t)
  have inj : Function.Injective seq := by
    intro t u eq
    exact Nat.add_left_cancel (grow.injective eq)
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro _ ⟨t,rfl⟩
  exact hT _ (Nat.le_add_right T t)

/-- Rational-β formulation in the original window. Every radius is a positive
    integer lying strictly between the two prescribed real numbers. -/
theorem rational_hits {β L : ℝ} {R : ℕ → ℝ}
    (rational : ∃ r : ℚ, (r:ℝ) = β) (l : 1/10 < β) (h : β < 1/8)
    (above : 11/8-10*β < L) (expansion : Expansion β L R) :
    Set.Infinite {N : ℕ | ∃ n : ℕ, 0 < n ∧ β*(n:ℝ)^2 < N ∧ (N:ℝ) < R n} := by
  obtain ⟨P,Q,q,rat⟩ := ratio_data (by linarith only [l]) rational
  exact infinitely_many q rat l h ((below_original β).trans above) expansion

end RadiusPhase
