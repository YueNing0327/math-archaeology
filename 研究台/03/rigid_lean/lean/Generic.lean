/-
SPDX-License-Identifier: Apache-2.0
Exceptional raw-power orders for arbitrary countable palettes.
-/
import Moments

namespace MomentBridge
open Finset
noncomputable section

def coincidences (a b : Multiset ℝ) : Set ℝ :=
  {t | 0 < t ∧ power a t = power b t}

/-- Each unequal pair rules out only finitely many orders, with the
    strict bound controlled by the number of *uncancelled* atoms. -/
theorem finite_coincidences {a b : Multiset ℝ} (ha : nonneg a) (hb : nonneg b)
    (len : a.card = b.card) (ne : a ≠ b) :
    (coincidences a b).Finite ∧ (coincidences a b).ncard < (different a b).card := by
  have bound : ∀ T : Finset ℝ, (T : Set ℝ) ⊆ coincidences a b →
      T.card < (different a b).card := by
    intro T sub
    apply lt_of_not_ge
    exact fun big => ne (rigid ha hb len big (fun _ h => (sub h).1) (fun _ h => (sub h).2))
  have fin : (coincidences a b).Finite := by
    rw [← Set.not_infinite]
    intro inf
    obtain ⟨T,sub,e⟩ := inf.exists_subset_card_eq (different a b).card
    exact (bound T sub).ne e
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin]
  exact bound _ (by rw [fin.coe_toFinset])

variable {α : Type*}

/-- A single exceptional set *independent* of the two sample sizes. -/
def bad (f : α → ℝ) : Set ℝ :=
  ⋃ a : Multiset α, ⋃ b : Multiset α,
    {t | a.card = b.card ∧ nonneg (a.map f) ∧ nonneg (b.map f) ∧
      a.map f ≠ b.map f ∧ t ∈ coincidences (a.map f) (b.map f)}

theorem countable_bad [Countable α] (f : α → ℝ) : (bad f).Countable := by
  refine Set.countable_iUnion fun a => Set.countable_iUnion fun b => ?_
  let S := {t | a.card = b.card ∧ nonneg (a.map f) ∧ nonneg (b.map f) ∧
      a.map f ≠ b.map f ∧ t ∈ coincidences (a.map f) (b.map f)}
  change S.Countable
  by_cases hn : S.Nonempty
  · obtain ⟨_,h,h1,h2,ne,_⟩ := hn
    have hc : (a.map f).card = (b.map f).card := by simpa
    exact (finite_coincidences h1 h2 hc ne).1.countable.mono fun _ e => e.2.2.2.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.countable_empty

theorem generic_histogram {f : α → ℝ} {t : ℝ} (ht : 0 < t) (good : t ∉ bad f)
    {a b : Multiset α} (ha : nonneg (a.map f)) (hb : nonneg (b.map f))
    (len : a.card = b.card)
    (readings : power (a.map f) t = power (b.map f) t) :
    a.map f = b.map f := by
  by_contra ne
  exact good (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, len,ha,hb,ne,ht,readings⟩⟩)

/-- Generic orders occur in every open subinterval of the positive axis. -/
theorem outside [Countable α] (f : α → ℝ) {l r : ℝ} (hl : 0 ≤ l) (hlt : l < r) :
    ∃ t : ℝ, t ∈ Set.Ioo l r ∧ 0 < t ∧ t ∉ bad f := by
  by_contra! failure
  have sub : Set.Ioo l r ⊆ bad f := fun t ht => failure t ht (hl.trans_lt ht.1)
  have m := MeasureTheory.measure_mono (μ:=MeasureTheory.volume) sub
  rw [Real.volume_Ioo,(countable_bad f).measure_zero] at m
  exact (not_lt_of_ge m) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))

abbrev natural : ℕ → ℝ := fun n => n

theorem natural_nonneg (a : Multiset ℕ) : nonneg (a.map natural) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  exact Nat.cast_nonneg _

theorem single_integer_order {t : ℝ} (ht : 0 < t) (good : t ∉ bad natural)
    {a b : Multiset ℕ} (len : a.card = b.card)
    (readings : power (a.map natural) t = power (b.map natural) t) : a = b :=
  Multiset.map_injective (f:=natural) Nat.cast_injective
    (generic_histogram ht good (natural_nonneg _) (natural_nonneg _) len readings)

end
end MomentBridge
