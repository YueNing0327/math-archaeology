/-
SPDX-License-Identifier: Apache-2.0
First hits from the actual label law, and a finite deterministic realization.
-/
import Fractional
import HarmonicMean

open Finset HarmonicMenu
open scoped Classical
noncomputable section
namespace RankRead
open Law

variable {n : ℕ} {C : Type} [Fintype C]

theorem event_table {I : Type} [Fintype I] [DecidableEq I]
    (q : Law (Fin n)) (P : I → Fin n → Prop) [∀ i, DecidablePred (P i)] :
    (table (fun _ : I => q)).E (fun u => if ∀ i, P i (u i) then 1 else 0) =
      ∏ i, q.E (fun x => if P i x then 1 else 0) := by
  have he (u : I → Fin n) : (if ∀ i, P i (u i) then (1 : ℝ) else 0) =
      ∏ i, if P i (u i) then (1 : ℝ) else 0 := by
    split
    next h => simp only [h,ite_true,prod_const_one]
    next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
  simp only [E, table, he, Fintype.prod_sum, prod_mul_distrib]

theorem hit_probability (q : Law (Fin n)) (S : Finset (Fin n)) :
    q.E (fun x => if x ∈ S then 1 else 0) = supportCost q S := by
  simp only [E, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, supportCost]

theorem miss_probability (q : Law (Fin n)) (S : Finset (Fin n)) :
    q.E (fun x => if x ∉ S then 1 else 0) = 1 - supportCost q S := by
  rw [← hit_probability q S]
  refine Eq.trans (b := q.E (fun x => 1 - (if x ∈ S then 1 else 0))) ?_ ?_
  · exact q.E_congr fun x => by by_cases hx : x ∈ S <;> simp [hx]
  · rw [E_sub, E_const]

/-- The cylinder event of j consecutive misses followed by a success. -/
def hitAt (q : Law (Fin n)) (S : Finset (Fin n)) (j : ℕ) :=
  (table (fun _ : Fin (j+1) => q)).E
    (fun u => if ∀ i, (u i ∈ S ↔ i = Fin.last j) then 1 else 0)

theorem hitAt_eq (q : Law (Fin n)) (S : Finset (Fin n)) (j : ℕ) :
    hitAt q S j = arrival (supportCost q S) j := by
  unfold hitAt
  have he := event_table q (fun i x => (x ∈ S ↔ i = Fin.last j))
  refine Eq.trans ?_ (he.trans ?_)
  · refine E_congr _ fun u => ?_
    split <;> simp_all only
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, iff_false, iff_true, miss_probability, hit_probability,
    prod_const, card_univ, Fintype.card_fin, arrival, mul_comm]

theorem hitAt_mean (q : Law (Fin n)) (S : Finset (Fin n)) (hs : 0 < supportCost q S) :
    HasSum (hitAt q S) 1 ∧
    HasSum (fun j => hitAt q S j * h j) (-Real.log (supportCost q S)) := by
  rw [show hitAt q S = arrival (supportCost q S) from funext (hitAt_eq q S)]
  exact ⟨arrival_sum hs (cost_one q S),first_hit_harmonic hs (cost_one q S)⟩

namespace Model
variable (m : Model C n)

def future (q : Law (Fin n)) (i : ℕ) (c : C) := value (m.hit q c) i

def debt (q : Law (Fin n)) (i : ℕ) (T : Finset C) :=
  ∑ c ∈ T, m.w.mass c * m.future q i c

def trial (q : Law (Fin n)) (i : ℕ) (T : Finset C) (x : Fin n) :=
  ∑ c ∈ T, m.w.mass c *
    (if x ∈ m.menu c then h i else m.future q (i+1) c)

theorem trial_mean {q : Law (Fin n)} (hq : m.covers q) (i : ℕ) (T : Finset C) :
    q.E (m.trial q i T) = m.debt q i T := by
  unfold trial debt
  rw [E_sum q T (fun c x => m.w.mass c *
    (if x ∈ m.menu c then h i else m.future q (i+1) c))]
  refine sum_congr rfl fun c _ => ?_
  rw [E_mul, future, future, value_step (hq c) (cost_one _ _) i]
  congr 1
  let V := value (m.hit q c) (i+1)
  calc
    _ = q.E (fun x => h i * (if x ∈ m.menu c then 1 else 0) +
        V * (if x ∉ m.menu c then 1 else 0)) := by
      refine q.E_congr fun x => ?_
      by_cases h : x ∈ m.menu c <;> simp [h,V]
    _ = _ := by rw [E_add,E_mul,E_mul,hit_probability,miss_probability,hit]; dsimp [V,hit]; ring

theorem next_label (hw : m.positive) {q : Law (Fin n)} (hq : m.covers q)
    (i : ℕ) {T : Finset C} (ht : T.Nonempty) :
    ∃ x, (∃ c ∈ T, x ∈ m.menu c) ∧ m.trial q i T x ≤ m.debt q i T := by
  obtain ⟨a,_⟩ := q.positive_atom
  obtain ⟨x,_,hx⟩ := exists_min_image univ (m.trial q i T) ⟨a,mem_univ _⟩
  have hle : m.trial q i T x ≤ m.debt q i T := by
    rw [← m.trial_mean hq, ← q.E_const (m.trial q i T x)]
    exact q.E_mono fun y _ => hx y (mem_univ _)
  refine ⟨x,?_,hle⟩
  by_contra hmiss
  refine hle.not_gt (sum_lt_sum_of_nonempty ht ?_)
  intro c hc
  have h : x ∉ m.menu c := fun h => hmiss ⟨c,hc,h⟩
  rw [ite_eq_right h]
  exact mul_lt_mul_of_pos_left (value_lt_next (hq c) (cost_one _ _) i) (hw c)

/-- Greedily minimize the conditional expected terminal cost. The selected label
covers at least one active record; thus it has never been used before. Fill any
unused final positions arbitrarily to obtain a permutation. -/
theorem place [NeZero n] (hw : m.positive) {q : Law (Fin n)} (hq : m.covers q)
    (A : Finset (Fin n)) (T : Finset C) (i : ℕ) (hi : i + A.card = n)
    (ha : ∀ c ∈ T, m.menu c ⊆ A) :
    ∃ (r : Fin n → Fin n) (f : C → Fin n), Set.InjOn r A ∧
      (∀ x ∈ A, i ≤ (r x).val) ∧
      (∀ c ∈ T, f c ∈ m.menu c ∧ ∀ x ∈ m.menu c, r (f c) ≤ r x) ∧
      (∑ c ∈ T, m.w.mass c * h (r (f c)).val) ≤ m.debt q i T := by
  by_cases hA : A.Nonempty
  · have hpos := card_pos.mpr hA
    have hex : ∃ x ∈ A, m.trial q i T x ≤ m.debt q i T := by
      rcases T.eq_empty_or_nonempty with ht|ht
      · obtain ⟨x,hx⟩ := hA
        exact ⟨x,hx,by simp [ht,trial,debt]⟩
      obtain ⟨x,⟨c,hc,hx⟩,hle⟩ := m.next_label hw hq i ht
      exact ⟨x,ha c hc hx,hle⟩
    obtain ⟨x,hx,hle⟩ := hex
    let U := T.filter fun c => x ∉ m.menu c
    have hu (c) (hc : c ∈ U) : m.menu c ⊆ A.erase x := by
      obtain ⟨hin,hout⟩ := mem_filter.mp hc
      exact fun y hy => mem_erase.mpr ⟨fun h => hout (h ▸ hy),ha c hin hy⟩
    obtain ⟨r,f,hr,hmin,hf,hdebt⟩ :=
      place hw hq (A.erase x) U (i+1) (by rw [card_erase_of_mem hx]; omega) hu
    let R := fun y => if y = x then (⟨i,by omega⟩ : Fin n) else r y
    let F := fun c => if x ∈ m.menu c then x else f c
    have hrx : (R x).val = i := by simp [R]
    have hye (y) (hy : y ∈ A) (h : y ≠ x) : i < (R y).val := by
      rw [show R y = r y from ite_eq_right h]
      exact hmin y (mem_erase.mpr ⟨h,hy⟩)
    have hR (y) (hy : y ∈ A) : i ≤ (R y).val := by
      by_cases h : y = x
      · rw [h,hrx]
      · exact (hye y hy h).le
    refine ⟨R,F,?_,hR,?_,?_⟩
    · intro y hy z hz h
      by_cases hy' : y = x
      · by_contra he
        have h' := hye z hz (fun hzx => he (hy'.trans hzx.symm))
        rw [← h,hy',hrx] at h'
        exact lt_irrefl _ h'
      by_cases hz' : z = x
      · have h' := hye y hy hy'
        rw [h,hz',hrx] at h'
        exact False.elim (lt_irrefl _ h')
      exact hr (mem_erase.mpr ⟨hy',hy⟩) (mem_erase.mpr ⟨hz',hz⟩)
        (by simpa only [R,ite_eq_right hy',ite_eq_right hz'] using h)
    · intro c hc
      by_cases hh : x ∈ m.menu c
      · rw [show F c = x from ite_eq_left hh]
        exact ⟨hh, fun y hy => Fin.le_def.mpr (hrx.le.trans (hR y (ha c hc hy)))⟩
      have hc' : c ∈ U := mem_filter.mpr ⟨hc,hh⟩
      have hfc := hf c hc'
      rw [show F c = f c from ite_eq_right hh]
      refine ⟨hfc.1, fun y hy => ?_⟩
      have hne : f c ≠ x := (mem_erase.mp (hu c hc' hfc.1)).1
      have hny : y ≠ x := (mem_erase.mp (hu c hc' hy)).1
      simpa only [R,ite_eq_right hne,ite_eq_right hny] using hfc.2 y hy
    · refine le_trans ?_ hle
      let L := fun c => m.w.mass c * h (R (F c)).val
      let D := fun c => m.w.mass c * (if x ∈ m.menu c then h i else m.future q (i+1) c)
      change ∑ c ∈ T, L c ≤ ∑ c ∈ T, D c
      rw [← sum_filter_add_sum_filter_not T (fun c => x ∈ m.menu c) L,
          ← sum_filter_add_sum_filter_not T (fun c => x ∈ m.menu c) D]
      apply add_le_add
      · exact le_of_eq (sum_congr rfl fun c hc => by
          simp only [L,D,F,ite_eq_left (mem_filter.mp hc).2,hrx])
      · refine le_trans (le_of_eq ?_) (hdebt.trans (le_of_eq ?_))
        · refine sum_congr rfl fun c hc => ?_
          have hne := (mem_erase.mp (hu c hc (hf c hc).1)).1
          simp only [L,F,ite_eq_right (mem_filter.mp hc).2,R,ite_eq_right hne]
        · exact sum_congr rfl fun c hc => by
            simp only [D,ite_eq_right (mem_filter.mp hc).2]
  · have hT : T = ∅ := by
      by_contra ht
      obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr ht
      exact hA ((m.menu_ne c).mono (ha c hc))
    refine ⟨id,fun _ => 0,Set.injOn_id _,?_,?_,?_⟩
    · exact fun x hx => False.elim (hA ⟨x,hx⟩)
    · simp [hT]
    · simp [hT, debt]
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hx

theorem first_hit_order [NeZero n] (hw : m.positive) {q : Law (Fin n)} (hq : m.covers q) :
    ∃ (p : Equiv.Perm (Fin n)) (f : C → Fin n), m.legal f ∧
      (∀ c, ∀ x ∈ m.menu c, p (f c) ≤ p x) ∧
      m.w.E (fun c => h (p (f c)).val) ≤ m.charge q := by
  obtain ⟨r,f,hr,_,hf,hv⟩ := m.place hw hq univ univ 0 (by simp) (fun _ _ => subset_univ _)
  have hi : Function.Injective r := fun _ _ he => hr (mem_univ _) (mem_univ _) he
  let p := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hi)
  refine ⟨p,f,fun c => (m.mem_menu c _).mp (hf c (mem_univ _)).1,
    fun c => (hf c (mem_univ _)).2,hv.trans (le_of_eq ?_)⟩
  exact sum_congr rfl fun c _ => congrArg (m.w.mass c * ·) (value_zero (hq c) (cost_one _ _))

end Model
end RankRead
