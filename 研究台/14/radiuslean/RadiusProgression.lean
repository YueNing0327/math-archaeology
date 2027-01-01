/-
SPDX-License-Identifier: Apache-2.0
For rational β, an arithmetic progression of indices preserves the exact
positive gap. The accompanying integer radii are a quadratic progression.
-/
import RadiusPhase
import Mathlib.Data.Rat.Cast.Order

noncomputable section
namespace RadiusPhase

def indexAt (β : ℝ) (Q t : ℕ) : ℕ := seedIndex β + Q*t

def radiusAt (β : ℝ) (P Q t : ℕ) : ℕ :=
  seedHeight β + P*t*(2*seedIndex β + Q*t)

theorem repeat_gap {β : ℝ} {P Q : ℕ} (rat : β * Q = P) (j d t : ℕ) :
    gap β (j+Q*t) (d+P*t*(2*j+Q*t)) = gap β j d := by
  unfold gap
  push_cast
  rw [← rat]
  ring

theorem phase_repeats {β : ℝ} {P Q : ℕ} (rat : β * Q = P) (t : ℕ) :
    gap β (indexAt β Q t) (radiusAt β P Q t) = phase β :=
  repeat_gap rat _ _ t

theorem radius_eq {β : ℝ} {P Q : ℕ} (rat : β * Q = P) (t : ℕ) :
    (radiusAt β P Q t : ℝ) = β * (indexAt β Q t : ℝ)^2 + phase β := by
  have e := phase_repeats rat t
  unfold gap at e
  exact (sub_eq_iff_eq_add'.mp e)

theorem index_positive (β : ℝ) (Q t : ℕ) : 0 < indexAt β Q t :=
  (index_pos β).trans_le (Nat.le_add_right _ _)

theorem radius_positive (β : ℝ) (P Q t : ℕ) : 0 < radiusAt β P Q t :=
  (height_pos β).trans_le (Nat.le_add_right _ _)

theorem index_grows (β : ℝ) {Q : ℕ} (q : 0 < Q) : StrictMono (indexAt β Q) :=
  fun _ _ hs => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hs q) _

theorem radius_grows {β : ℝ} {P Q : ℕ} (bp : 0 < β) (q : 0 < Q) (rat : β * Q = P) :
    StrictMono (radiusAt β P Q) := by
  intro t u h
  have e : (indexAt β Q t : ℝ) < indexAt β Q u := Nat.cast_lt.mpr (index_grows β q h)
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [radius_eq rat,radius_eq rat]
  exact add_lt_add_left (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ e (Nat.cast_nonneg _) (by norm_num : (2:ℕ) ≠ 0)) bp) _

theorem in_original_strip {β : ℝ} {P Q : ℕ} (rat : β * Q = P)
    (l : 1/10 < β) (h : β < 1/8) (t : ℕ) :
    0 < (radiusAt β P Q t:ℝ) - β*(indexAt β Q t:ℝ)^2 ∧
      (radiusAt β P Q t:ℝ) - β*(indexAt β Q t:ℝ)^2 < 11/8 - 10*β := by
  change 0 < gap β _ _ ∧ gap β _ _ < _
  rw [phase_repeats rat]
  exact seed_window l h (below_original β)

/-- The radii are exactly the first integers strictly above the unperturbed
    values; in particular none of those unperturbed values is integral. -/
theorem radius_floor {β : ℝ} {P Q : ℕ} (rat : β * Q = P)
    (l : 1/10 < β) (h : β < 1/8) (t : ℕ) :
    radiusAt β P Q t = ⌊β * (indexAt β Q t:ℝ)^2⌋₊ + 1 := by
  let N := radiusAt β P Q t
  let x := β * (indexAt β Q t:ℝ)^2
  have b : 0 < β := by linarith
  have xp : 0 ≤ x := mul_nonneg b.le (sq_nonneg _)
  have pos : 1 ≤ N := radius_positive _ _ _ _
  have e : (N:ℝ) = x + phase β := radius_eq rat _
  have upper := (phase_bounds l h).2.trans (min_le_left _ _)
  have lower := (phase_bounds l h).1
  have k : ⌊x⌋₊ = N-1 := by
    rw [Nat.floor_eq_iff xp,Nat.cast_sub pos,Nat.cast_one]
    constructor <;> linarith only [upper,lower,e]
  change N = ⌊x⌋₊+1
  omega

/-- Connect a real parameter known to be a rational cast to natural numerator
    and positive denominator, without assuming a reduced presentation. -/
theorem ratio_data {β : ℝ} (bp : 0 < β) (rational : ∃ r : ℚ, (r:ℝ) = β) :
    ∃ P Q : ℕ, 0 < Q ∧ β * Q = P := by
  obtain ⟨r,rfl⟩ := rational
  have p : 0 ≤ r.num := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp bp.le)
  refine ⟨r.num.toNat,r.den,r.den_pos,?_⟩
  have d : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  rw [Rat.cast_def,div_mul_cancel₀ _ d.ne']
  exact_mod_cast (Int.toNat_of_nonneg p).symm

end RadiusPhase
