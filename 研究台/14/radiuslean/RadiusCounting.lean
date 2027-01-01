/-
SPDX-License-Identifier: Apache-2.0
Counting a spaced sequence with bounded displacement in the square-root coordinate.
The interval is open on the left and closed on the right. Error is uniform in X,Y.
-/
import RadiusTail
import Mathlib.Order.Interval.Finset.Nat

open Filter Finset
open scoped Classical
noncomputable section
namespace RadiusPhase

/-- A finite set, counted by distinct radii rather than witness multiplicity. -/
def window (good : ℕ → Prop) (X Y : ℝ) : Finset ℕ :=
  (Ioc ⌊X⌋₊ ⌊Y⌋₊).filter good

def amount (good : ℕ → Prop) (X Y : ℝ) : ℝ := #(window good X Y)

def selected (good : ℕ → Prop) (f : ℕ → ℕ) (N : ℕ) : Prop :=
  good N ∧ ∃ t, f t = N

theorem window_mem {X Y : ℝ} (hx : 0 ≤ X) (xy : X ≤ Y) (good : ℕ → Prop) (N : ℕ) :
    N ∈ window good X Y ↔ (X < N ∧ (N:ℝ) ≤ Y) ∧ good N := by
  rw [window,mem_filter,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff (hx.trans xy)]

theorem window_scaled {X Y a : ℝ} (hx : 0 ≤ X) (xy : X ≤ Y) (ha : 0 < a)
    (good : ℕ → Prop) (N : ℕ) :
    N ∈ window good X Y ↔
      (√X / a < √(N:ℝ) / a ∧ √(N:ℝ) / a ≤ √Y / a) ∧ good N := by
  rw [window_mem hx xy,div_lt_div_iff_of_pos_right ha,div_le_div_iff_of_pos_right ha,
    Real.sqrt_lt_sqrt_iff hx,Real.sqrt_le_sqrt_iff (hx.trans xy)]

theorem amount_mono {A B : ℕ → Prop} (h : ∀ N, A N → B N) (X Y : ℝ) :
    amount A X Y ≤ amount B X Y := by
  unfold amount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hi,ha⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,h n ha⟩

section Bounds

variable {f : ℕ → ℕ} {a X Y : ℝ} {good : ℕ → Prop} {K T : ℕ}

/-- Each index t corresponds to a radius f(t) whose square root differs from
    the grid point a t by between 0 and a K. -/
def Spaced (f : ℕ → ℕ) (a : ℝ) (K : ℕ) : Prop :=
  ∀ t : ℕ, (t:ℝ) ≤ √(f t:ℝ) / a ∧ √(f t:ℝ) / a ≤ (t:ℝ) + K

theorem count_lower (ha : 0 < a) (hx : 0 ≤ X) (xy : X ≤ Y)
    (inj : Function.Injective f) (sp : Spaced f a K)
    (tail : ∀ t : ℕ, T ≤ t → good (f t)) :
    (√Y-√X)/a - ((T:ℝ)+K+2) ≤ amount (selected good f) X Y := by
  let x := √X/a
  let y := √Y/a
  let L := T + ⌊x⌋₊ + 1
  let U := ⌊y⌋₊ - K
  have sub : (Ico L U).image f ⊆ window (selected good f) X Y := by
    intro N hit
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hit
    obtain ⟨l,u⟩ := mem_Ico.mp ht
    have e : ⌊x⌋₊ < t := by unfold L at l; omega
    have r : t+K ≤ ⌊y⌋₊ := by unfold U at u; omega
    have left : x < t := (Nat.floor_lt (div_nonneg (Real.sqrt_nonneg _) ha.le)).mp e
    have right : (t:ℝ)+K ≤ y := by
      rw [← Nat.cast_add]
      exact (Nat.le_floor_iff (div_nonneg (Real.sqrt_nonneg _) ha.le)).mp r
    exact (window_scaled hx xy ha _ _).mpr ⟨⟨left.trans_le (sp t).1,(sp t).2.trans right⟩,
      tail t (by unfold L at l; omega),t,rfl⟩
  have z := card_le_card sub
  rw [card_image_of_injective _ inj,Nat.card_Ico] at z
  have c : ⌊y⌋₊ ≤ #(window (selected good f) X Y) + T + ⌊x⌋₊ + 1 + K := by
    unfold U L at z
    omega
  have e := (Nat.cast_le (α:=ℝ)).mpr c
  push_cast at e
  have p : (⌊x⌋₊:ℝ) ≤ x := Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) ha.le)
  rw [sub_div]
  change y-x-((T:ℝ)+K+2) ≤ (#(window (selected good f) X Y):ℝ)
  linarith only [p,e,Nat.lt_floor_add_one y]

theorem count_upper (ha : 0 < a) (hx : 0 ≤ X) (xy : X ≤ Y)
    (sp : Spaced f a K) (good : ℕ → Prop) :
    amount (selected good f) X Y ≤ (√Y-√X)/a + ((K:ℝ)+2) := by
  let x := √X/a
  let y := √Y/a
  let L := ⌊x⌋₊ - K
  let U := ⌊y⌋₊ + 1
  have sub : window (selected good f) X Y ⊆ (Ico L U).image f := by
    intro N hit
    obtain ⟨⟨l,u⟩,_,t,rfl⟩ := (window_scaled hx xy ha _ _).mp hit
    have lower : ⌊x⌋₊ < t+K := by
      apply (Nat.floor_lt (div_nonneg (Real.sqrt_nonneg _) ha.le)).mpr
      rw [Nat.cast_add]
      exact l.trans_le (sp t).2
    have upper : t ≤ ⌊y⌋₊ :=
      (Nat.le_floor_iff (div_nonneg (Real.sqrt_nonneg _) ha.le)).mpr ((sp t).1.trans u)
    exact mem_image.mpr ⟨t,mem_Ico.mpr (by unfold L U; omega),rfl⟩
  have z := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico] at z
  have ord : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt xy) ha.le)
  have c : #(window (selected good f) X Y) + ⌊x⌋₊ ≤ ⌊y⌋₊ + 1 + K := by
    unfold U L at z
    omega
  have e := (Nat.cast_le (α:=ℝ)).mpr c
  push_cast at e
  have p : (⌊y⌋₊:ℝ) ≤ y := Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) ha.le)
  rw [sub_div]
  change (#(window (selected good f) X Y):ℝ) ≤ y-x+((K:ℝ)+2)
  linarith only [p,e,Nat.lt_floor_add_one x]

theorem count_approx (ha : 0 < a) (inj : Function.Injective f) (sp : Spaced f a K)
    (tail : ∀ᶠ t : ℕ in atTop, good (f t)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 0 ≤ X → X ≤ Y →
      |amount (selected good f) X Y - (√Y-√X)/a| ≤ C := by
  obtain ⟨t,h⟩ := eventually_atTop.mp tail
  refine ⟨(t:ℝ)+K+2,by positivity,?_⟩
  intro X Y hx xy
  rw [abs_le]
  exact ⟨by linarith only [count_lower ha hx xy inj sp h],
    by linarith only [count_upper ha hx xy sp good,Nat.cast_nonneg (α:=ℝ) t]⟩

end Bounds
end RadiusPhase
