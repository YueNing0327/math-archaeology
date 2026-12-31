/-
SPDX-License-Identifier: Apache-2.0
Finite moment rigidity.  The number of positive masses with *different*
multiplicities is a sufficient number of distinct positive real orders.
-/
import Conjectures.Millennium.ExponentialChebyshevRigidity
import Mathlib

namespace MomentBridge
open Finset
noncomputable section

/-- The unnormalized raw power sum, including repeated values. -/
def power (a : Multiset ℝ) (t : ℝ) : ℝ := (a.map (fun x => x ^ t)).sum

def nonneg (a : Multiset ℝ) : Prop := ∀ x ∈ a, 0 ≤ x

def delta (a b : Multiset ℝ) (x : ℝ) : ℝ :=
  (a.count x : ℝ) - (b.count x : ℝ)

/-- The union is taken *before* deleting 0. -/
def support (a b : Multiset ℝ) : Finset ℝ := (a.toFinset ∪ b.toFinset).erase 0

def different (a b : Multiset ℝ) : Finset ℝ :=
  (support a b).filter (fun x => a.count x ≠ b.count x)

/-- The imported statement works over Fin n.  Reindex both the atoms and
    the measurement orders, converting powers to a sum of exponentials. -/
theorem chebyshev {D T : Finset ℝ} (c : ℝ → ℝ)
    (hD : ∀ x ∈ D, 0 < x) (hsize : D.card ≤ T.card)
    (hz : ∀ t ∈ T, (∑ x ∈ D, c x * x ^ t) = 0) :
    ∀ x ∈ D, c x = 0 := by
  obtain ⟨Y, sub, sz⟩ := Finset.exists_subset_card_eq hsize
  let u := D.orderEmbOfFin rfl
  let v := Y.orderEmbOfFin sz
  have mem (i) : u i ∈ D := D.orderEmbOfFin_mem rfl i
  have inj : Function.Injective (fun i => Real.log (u i)) := by
    intro i j hij
    exact u.injective (Real.log_injOn_pos (hD _ (mem i)) (hD _ (mem j)) hij)
  have pre (x : ℝ) (hx : x ∈ D) : ∃ i, u i = x := by
    change x ∈ Set.range (D.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact hx
  have van (j : Fin D.card) :
      (∑ i, c (u i) * Real.exp (Real.log (u i) * v j)) = 0 := by
    rw [← hz (v j) (sub (Y.orderEmbOfFin_mem sz j))]
    apply Finset.sum_bij (fun i _ => u i)
    · exact fun i _ => mem i
    · exact fun _ _ _ _ h => u.injective h
    · intro x hx
      obtain ⟨i,hi⟩ := pre x hx
      exact ⟨i,mem_univ _,hi⟩
    · intro i _
      rw [Real.rpow_def_of_pos (hD _ (mem i))]
  have eq := Conjectures.Millennium.ExponentialChebyshevRigidity D.card
    (fun i => Real.log (u i)) (fun i => c (u i)) v inj v.strictMono van
  intro x hx
  obtain ⟨i,rfl⟩ := pre x hx
  exact congrFun eq i

theorem extend_power (a : Multiset ℝ) (S : Finset ℝ) (hs : a.toFinset ⊆ S) (t : ℝ) :
    power a t = ∑ x ∈ S, (a.count x : ℝ) * x ^ t := by
  unfold power
  rw [Finset.sum_multiset_map_count]
  simp only [nsmul_eq_mul]
  apply Finset.sum_subset hs
  intro x _ hx
  rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hx)]
  simp

theorem signed_sum (a b : Multiset ℝ) {t : ℝ} (ht : 0 < t) :
    power a t - power b t = ∑ x ∈ different a b, delta a b x * x ^ t := by
  let S := a.toFinset ∪ b.toFinset
  rw [extend_power a S subset_union_left,extend_power b S subset_union_right,
    ← Finset.sum_sub_distrib]
  simp only [delta,sub_mul]
  symm
  have hsub : different a b ⊆ S :=
    (filter_subset _ _).trans (erase_subset _ _)
  apply Finset.sum_subset hsub
  intro x hx miss
  by_cases h : x = 0
  · simp [h,Real.zero_rpow ht.ne']
  · have eq : a.count x = b.count x := by
      by_contra he
      exact miss (mem_filter.mpr ⟨mem_erase.mpr ⟨h,hx⟩,he⟩)
    rw [eq,sub_self]

/-- Multiplicity at 0 is not seen by positive orders. Length recovers it. -/
theorem recover_zero {a b : Multiset ℝ} (len : a.card = b.card)
    (pos : ∀ x : ℝ, x ≠ 0 → a.count x = b.count x) : a = b := by
  apply Multiset.ext.mpr
  intro x
  by_cases h : x = 0
  · subst x
    let S := insert 0 (a.toFinset ∪ b.toFinset)
    have mem : (0:ℝ) ∈ S := mem_insert_self _ _
    have e : (∑ i ∈ S, a.count i) = ∑ i ∈ S, b.count i := by
      rw [Multiset.sum_count_eq_card (m:=a) (fun z hz =>
          mem_insert_of_mem (mem_union_left _ (Multiset.mem_toFinset.mpr hz))),
          Multiset.sum_count_eq_card (m:=b) (fun z hz =>
          mem_insert_of_mem (mem_union_right _ (Multiset.mem_toFinset.mpr hz))),len]
    have r : (∑ i ∈ S.erase 0, a.count i) = ∑ i ∈ S.erase 0, b.count i :=
      sum_congr rfl (fun i hi => pos i (mem_erase.mp hi).1)
    rw [← sum_erase_add S (fun i => a.count i) mem,
        ← sum_erase_add S (fun i => b.count i) mem,r] at e
    exact Nat.add_left_cancel e
  · exact pos x h

theorem rigid {a b : Multiset ℝ} {T : Finset ℝ}
    (ha : nonneg a) (hb : nonneg b) (len : a.card = b.card)
    (size : (different a b).card ≤ T.card)
    (ht : ∀ t ∈ T, 0 < t) (readings : ∀ t ∈ T, power a t = power b t) :
    a = b := by
  have positive : ∀ x ∈ different a b, 0 < x := by
    intro x hx
    obtain ⟨ne,mem⟩ := mem_erase.mp (mem_filter.mp hx).1
    refine lt_of_le_of_ne ?_ (Ne.symm ne)
    rcases mem_union.mp mem with h | h
    · exact ha x (Multiset.mem_toFinset.mp h)
    · exact hb x (Multiset.mem_toFinset.mp h)
  have coeff := chebyshev (delta a b) positive size (fun t h => by
    rw [← signed_sum a b (ht t h), readings t h, sub_self])
  apply recover_zero len
  intro x hx
  by_cases mem : x ∈ a.toFinset ∪ b.toFinset
  · by_contra neq
    have step := coeff x (mem_filter.mpr ⟨mem_erase.mpr ⟨hx,mem⟩,neq⟩)
    exact neq (by exact_mod_cast (sub_eq_zero.mp step : (a.count x : ℝ) = b.count x))
  · simp only [mem_union,Multiset.mem_toFinset,not_or] at mem
    rw [Multiset.count_eq_zero_of_notMem mem.1,Multiset.count_eq_zero_of_notMem mem.2]

theorem support_rigid {a b : Multiset ℝ} {T : Finset ℝ}
    (ha : nonneg a) (hb : nonneg b) (len : a.card = b.card)
    (size : (support a b).card ≤ T.card)
    (ht : ∀ t ∈ T, 0 < t) (readings : ∀ t ∈ T, power a t = power b t) :
    a = b :=
  rigid ha hb len ((Finset.card_le_card (filter_subset _ _)).trans size) ht readings

end
end MomentBridge
