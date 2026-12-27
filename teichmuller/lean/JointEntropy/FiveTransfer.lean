import JointEntropy.Balanced
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Fixed-normal transfer for exactly five points (exception.md §3,
packing/five.md §2). The normal is none; the other four labels are arbitrary.
Rather than exchange cycles one at a time, subtract all prescribed short
cycles and paths at once. The *signed* remainder is constant on the forward
edges. Its sign is handled before it is treated as a cycle weight. -/
noncomputable section
namespace JointEntropy.Five
open Finset

abbrev Node := Option (Fin 4)
abbrev Order4 := Equiv.Perm (Fin 4)
abbrev Flow := Node → Node → ℝ
abbrev Routing := Fin 4 → Fin 4 → ℝ

def vertex (e : Order4) (i : Fin 4) : Node := some (e i)
def forward (e : Order4) (q : Flow) (i : Fin 4) := q (vertex e i) (vertex e (i+1))
def jump (e : Order4) (q : Flow) (i : Fin 4) := q (vertex e i) (vertex e (i+2))
def back (e : Order4) (q : Flow) (i : Fin 4) := q (vertex e i) (vertex e (i+3))
def enter (e : Order4) (q : Flow) (i : Fin 4) := q none (vertex e i)
def leave (e : Order4) (q : Flow) (i : Fin 4) := q (vertex e i) none

structure Circulation (q : Flow) : Prop where
  nonneg : 0 ≤ q
  diag : ∀ x, q x x = 0
  balance : ∀ x, (∑ y, q x y) = ∑ y, q y x

def Misses (q : Flow) := ∀ e : Order4, ∃ i, forward e q i = 0

/-- The unit internal four-cycle; no other length is counted. -/
def circuit (e : Order4) : Flow
  | some i, some j => if e.symm j = e.symm i + 1 then 1 else 0
  | _, _ => 0

/-- A block with no internal four-cycle on its support can be decomposed
without using one. A separate argument below expands such blocks into
permutation covers; each cover is a disjoint union of simple cycles. -/
inductive Pack : Flow → ℝ → Prop
  | clear {q} (hq : Circulation q) (hm : Misses q) : Pack q 0
  | four (e : Order4) : Pack (circuit e) 1
  | add {q r : Flow} {u v : ℝ} (hq : Pack q u) (hr : Pack r v) : Pack (q+r) (u+v)
  | scale {q : Flow} {u t : ℝ} (ht : 0 ≤ t) (hq : Pack q u) : Pack (t • q) (t*u)

variable {e : Order4} {q r : Flow} {π τ : Routing} {u : ℝ}

theorem Pack.nonneg (hp : Pack q u) : 0 ≤ u := by
  induction hp with
  | clear => exact le_rfl
  | four => exact zero_le_one
  | add _ _ ia ib => exact add_nonneg ia ib
  | scale ht _ ih => exact mul_nonneg ht ih

private theorem sum_labels (e : Order4) (f : Node → ℝ) :
    ∑ x, f x = f none + ∑ i, f (vertex e i) := by
  rw [Fintype.sum_option, ← Equiv.sum_comp e (fun i => f (some i))]
  rfl

private theorem sum_local (e : Order4) (f : Node → ℝ) (i : Fin 4) :
    ∑ x, f x = f none + (f (vertex e i) + f (vertex e (i+1)) +
      f (vertex e (i+2)) + f (vertex e (i+3))) := by
  rw [sum_labels e, ← Equiv.sum_comp (Equiv.addLeft i) (fun j => f (vertex e j)),
    Fin.sum_univ_four]
  simp only [Equiv.coe_addLeft, add_zero]

private theorem cycle_ids : ∀ i : Fin 4,
    i+1+3=i ∧ i+2+2=i ∧ i+3+1=i ∧ i+3+2=i+1 ∧ i+1 ≠ i ∧
    i+2 ≠ i ∧ i+3 ≠ i ∧ i+2 ≠ i+1 ∧ i+3 ≠ i+1 ∧ i+3 ≠ i+2 := by decide

/-- Conservation in cyclic coordinates. -/
private theorem local_balance (e : Order4) (q : Flow) (i : Fin 4) :
    ((∑ y, q (vertex e i) y) = ∑ y, q y (vertex e i)) ↔
      forward e q i - forward e q (i+3) =
        back e q (i+1) - back e q i + (jump e q (i+2) - jump e q i)
        + (enter e q i - leave e q i) := by
  rw [sum_local e _ i, sum_local e _ i]
  obtain ⟨h₁, h₂, h₃, _⟩ := cycle_ids i
  unfold forward back jump enter leave
  rw [h₁, h₂, h₃]
  constructor <;> intro h <;> linarith only [h]

private theorem every_free (e : Order4) {P : Node → Prop}
    (hn : P none) (hs : ∀ i, P (vertex e i)) (x : Node) : P x := by
  cases x with
  | none => exact hn
  | some j => simpa [vertex] using hs (e.symm j)

private theorem circ_free (e : Order4) (i j : Fin 4) :
    circuit e (vertex e i) (vertex e j) = if j = i + 1 then 1 else 0 := by
  simp [circuit, vertex]

private theorem circ_bal (e : Order4) : Circulation (circuit e) := by
  constructor
  · intro x y
    cases x <;> cases y <;> simp [circuit]; split <;> simp
  · refine every_free e rfl fun i => ?_
    rw [circ_free, ite_eq_right (cycle_ids i).2.2.2.2.1.symm]
  · refine every_free e (by simp [circuit]) fun i => ?_
    rw [local_balance]
    obtain ⟨h₁, h₂, h₃, _, _, _, _, h₈, h₉, _⟩ := cycle_ids i
    have h₂' : i ≠ i+2+1 := by revert i; decide
    have h₁' : i ≠ i+1+1 := by revert i; decide
    unfold forward back jump enter leave
    simp only [h₁, h₂, h₃, h₁', h₂', h₈, h₉, ite_true, ite_false,
      vertex, circuit, Equiv.symm_apply_apply]
    ring

/-- A directed normal path starts at i, ends at j, and uses the edge r→r+1
precisely when the cyclic distance to r is less than the distance to j. -/
def traverses (i j r : Fin 4) : Prop := (r-i).val < (j-i).val

instance (i j r : Fin 4) : Decidable (traverses i j r) :=
  inferInstanceAs (Decidable ((r-i).val < (j-i).val))

def load (π : Routing) (r : Fin 4) : ℝ :=
  ∑ i, ∑ j, if traverses i j r then π i j else 0

def routeIn (π : Routing) (i : Fin 4) := ∑ j, π i j
def routeOut (π : Routing) (j : Fin 4) := ∑ i, π i j

def Couples (e : Order4) (q : Flow) (π : Routing) : Prop :=
  0 ≤ π ∧ (∀ i, routeIn π i = enter e q i) ∧ (∀ i, routeOut π i = leave e q i)

private theorem path_incidence : ∀ i j r : Fin 4,
    (if traverses i j r then 1 else 0 : ℕ) + (if j = r then 1 else 0) =
    (if traverses i j (r+3) then 1 else 0) + (if i = r then 1 else 0) := by decide

private theorem load_balance (π : Routing) (r : Fin 4) :
    load π r - load π (r+3) = routeIn π r - routeOut π r := by
  have h (i j : Fin 4) :
      (if traverses i j r then π i j else 0) - (if traverses i j (r+3) then π i j else 0) =
      (if i = r then π i j else 0) - (if j = r then π i j else 0) := by
    have hh := path_incidence i j r
    split_ifs at hh ⊢ <;> first | omega | ring
  unfold load routeIn routeOut
  simp_rw [← sum_sub_distrib, h]
  have he (i : Fin 4) : (∑ j, if i = r then π i j else 0) =
      if i = r then ∑ j, π i j else 0 := by by_cases hi : i = r <;> simp [hi]
  simp [sum_sub_distrib, he]

private theorem load_nonneg (hπ : 0 ≤ π) (i : Fin 4) : 0 ≤ load π i :=
  sum_nonneg fun j _ => sum_nonneg fun k _ => ite_nonneg (hπ j k) le_rfl

/-- Each reverse edge at i+1 uses forward i. Each jump at j uses
both forward j+2 and forward j+3; the latter is its assigned predecessor. -/
def occupied (B J : Fin 4 → ℝ) (π : Routing) (i : Fin 4) : ℝ :=
  B (i+1) + J (i+1) + J (i+2) + load π i

def remainder (e : Order4) (q : Flow) (π : Routing) (i : Fin 4) : ℝ :=
  forward e q i - occupied (back e q) (jump e q) π i

theorem remainder_const (hq : Circulation q) (hπ : Couples e q π) (i : Fin 4) :
    remainder e q π i = remainder e q π 0 := by
  have hs (j : Fin 4) : remainder e q π j = remainder e q π (j+3) := by
    have hb := (local_balance e q j).mp (hq.balance _)
    have hl := load_balance π j
    rw [hπ.2.1, hπ.2.2] at hl
    obtain ⟨_, _, h₃, h₄, _⟩ := cycle_ids j
    unfold remainder occupied
    rw [h₃, h₄]
    linarith only [hb, hl]
  have h₁ : remainder e q π 1 = remainder e q π 0 := hs 1
  have h₂ : remainder e q π 2 = remainder e q π 1 := hs 2
  have h₃ : remainder e q π 3 = remainder e q π 2 := hs 3
  fin_cases i
  · rfl
  · exact h₁
  · exact h₂.trans h₁
  · exact h₃.trans (h₂.trans h₁)


private theorem quad : ∀ i j : Fin 4, j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 := by decide

private theorem flow_ext (e : Order4)
    (hd : ∀ i, q i i = r i i) (ha : ∀ i, enter e q i = enter e r i)
    (hb : ∀ i, leave e q i = leave e r i) (hf : ∀ i, forward e q i = forward e r i)
    (hj : ∀ i, jump e q i = jump e r i) (hr : ∀ i, back e q i = back e r i) : q = r := by
  funext x y
  revert y
  refine every_free e (P := fun x => ∀ y, q x y = r x y) ?_ (fun i => ?_) x
  · exact every_free e (P := fun y => q none y = r none y) (hd none) ha
  refine every_free e (P := fun y => q (vertex e i) y = r (vertex e i) y) (hb i) (fun j => ?_)
  rcases quad i j with rfl|rfl|rfl|rfl
  · exact hd _
  · exact hf i
  · exact hj i
  · exact hr i

/-- The standard packets: B j copies of j→j−1→j, J j copies of
j→j+2→j−1→j, and π i j copies of the normal path i→...→j.
The whole flow is specified edge by edge, with multiplicities. -/
def standard (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) : Flow
  | none, none => 0
  | none, some j => routeIn π (e.symm j)
  | some i, none => routeOut π (e.symm i)
  | some i, some j =>
    if e.symm j = e.symm i + 1 then occupied B J π (e.symm i)
    else if e.symm j = e.symm i + 2 then J (e.symm i)
    else if e.symm j = e.symm i + 3 then B (e.symm i) else 0

variable {B J : Fin 4 → ℝ}

private theorem standard_diag (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) (x : Node) :
    standard e B J π x x = 0 := by
  refine every_free e (P := fun i => standard e B J π i i = 0) rfl (fun i => ?_) x
  obtain ⟨_, _, _, _, ha, hb, hc, _⟩ := cycle_ids i
  simp [vertex, standard, ha.symm, hb.symm, hc.symm]

@[simp] theorem standard_forward (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) (i : Fin 4) :
    forward e (standard e B J π) i = occupied B J π i := by
  simp [vertex, forward, standard]

@[simp] theorem standard_jump (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) (i : Fin 4) :
    jump e (standard e B J π) i = J i := by
  have h : i + 2 ≠ i + 1 := by revert i; decide
  simp [vertex, jump, standard, h]

@[simp] theorem standard_back (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) (i : Fin 4) :
    back e (standard e B J π) i = B i := by
  have h : i + 3 ≠ i + 1 := by revert i; decide
  have h' : i + 3 ≠ i + 2 := by revert i; decide
  simp [vertex, back, standard, h, h']

@[simp] theorem standard_enter (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) (i : Fin 4) :
    enter e (standard e B J π) i = routeIn π i := by simp [vertex, enter, standard]

@[simp] theorem standard_leave (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) (i : Fin 4) :
    leave e (standard e B J π) i = routeOut π i := by simp [vertex, leave, standard]

private theorem occupied_nonneg (hb : 0 ≤ B) (hj : 0 ≤ J) (hπ : 0 ≤ π) (i : Fin 4) :
    0 ≤ occupied B J π i :=
  add_nonneg (add_nonneg (add_nonneg (hb _) (hj _)) (hj _)) (load_nonneg hπ i)

private theorem standard_bal (e : Order4) (hb : 0 ≤ B) (hj : 0 ≤ J) (hπ : 0 ≤ π) :
    Circulation (standard e B J π) := by
  refine ⟨?_, standard_diag e B J π, ?_⟩
  · intro x y
    change 0 ≤ standard e B J π x y
    cases x <;> cases y
    · exact le_rfl
    · simp only [standard, routeIn]; exact sum_nonneg fun _ _ => hπ _ _
    · simp only [standard, routeOut]; exact sum_nonneg fun _ _ => hπ _ _
    · exact ite_nonneg (occupied_nonneg hb hj hπ _) (ite_nonneg (hj _) (ite_nonneg (hb _) le_rfl))
  · refine every_free e ?_ fun i => ?_
    · rw [sum_labels e, sum_labels e]
      have h : (∑ i, enter e (standard e B J π) i) = ∑ i, leave e (standard e B J π) i := by
        simp only [standard_enter, standard_leave, routeIn, routeOut]
        exact sum_comm
      exact congrArg (_ + ·) h
    · obtain ⟨_, _, h₃, h₄, _⟩ := cycle_ids i
      rw [local_balance]
      simp only [standard_forward, standard_jump, standard_back, standard_enter,
        standard_leave, occupied, h₃, h₄]
      linarith only [load_balance π i]

/-- Group all paths starting at a with the short cycles whose non-forward
edge starts at a−1. No free edge of the packet enters a. -/
private def byStart (a : Fin 4) (B : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => if i+1 = a then B i else 0

private def routesFrom (a : Fin 4) (π : Routing) : Routing :=
  fun i j => if i = a then π i j else 0

private theorem packet_misses (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) (a : Fin 4) :
    Misses (standard e (byStart a B) (byStart a J) (routesFrom a π)) := by
  let s := standard e (byStart a B) (byStart a J) (routesFrom a π)
  have hz (i : Fin 4) : s (vertex e i) (vertex e a) = 0 := by
    obtain ⟨_, _, _, _, _, _, _, h₂, h₃, _⟩ := cycle_ids i
    rcases quad i a with h|h|h|h
    · rw [h]; exact standard_diag _ _ _ _ _
    · rw [h]
      change forward e (standard _ _ _ _) _ = _
      rw [standard_forward, occupied, h]
      have ha : i + 1 + 1 ≠ i + 1 := (cycle_ids (i+1)).2.2.2.2.1
      have hb : i + 2 + 1 ≠ i + 1 := (show ∀ k : Fin 4, k+2+1 ≠ k+1 by decide) i
      have hc : ∀ k j r : Fin 4, k = r+1 → ¬ traverses k j r := by decide
      have hd : load (routesFrom (i+1) π) i = 0 := by
        refine sum_eq_zero fun k _ => sum_eq_zero fun j _ => ?_
        by_cases hki : k = i + 1
        · rw [ite_eq_right (hc k j i hki)]
        · simp [routesFrom, hki]
      simp [byStart, ha, hb, hd]
    · rw [h]
      exact (standard_jump _ _ _ _ _).trans (by simp [byStart,h,h₂.symm])
    · rw [h]
      exact (standard_back _ _ _ _ _).trans (by simp [byStart,h,h₃.symm])
  intro f
  obtain ⟨j,hj⟩ := f.surjective (e a)
  obtain ⟨i, hi⟩ := e.surjective (f (j+3))
  refine ⟨j+3, ?_⟩
  change s (vertex f (j+3)) (vertex f (j+3+1)) = _
  simpa only [vertex, hi, (cycle_ids j).2.2.1, hj] using hz i

private theorem packet_sum (e : Order4) (B J : Fin 4 → ℝ) (π : Routing) :
    ∑ a, standard e (byStart a B) (byStart a J) (routesFrom a π) = standard e B J π := by
  funext x y
  simp only [Finset.sum_apply]
  have hin (i : Fin 4) : (∑ a, routeIn (routesFrom a π) i) = routeIn π i := by
    unfold routeIn
    rw [sum_comm]
    simp [routesFrom]
  have hout (i : Fin 4) : (∑ a, routeOut (routesFrom a π) i) = routeOut π i := by
    unfold routeOut
    rw [sum_comm]
    simp [routesFrom]
  have hl (i : Fin 4) : (∑ a, load (routesFrom a π) i) = load π i := by
    unfold load
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    by_cases h : traverses j k i <;> simp [h, routesFrom]
  cases x <;> cases y
  · simp [standard]
  · exact hin _
  · exact hout _
  · simp only [standard]
    split_ifs <;> simp [occupied, sum_add_distrib, hl, byStart]

private theorem zero_pack : Pack 0 0 :=
  .clear ⟨le_rfl, fun _ => rfl, by simp⟩ (fun _ => ⟨0, rfl⟩)

private theorem pack_sum {A : Fin 4 → Flow} (ha : ∀ i, Pack (A i) 0) (s : Finset (Fin 4)) :
    Pack (∑ i ∈ s, A i) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero_pack
  | @insert i s hi ih =>
    rw [sum_insert hi]
    simpa only [add_zero] using (ha i).add ih

theorem standard_pack (e : Order4) (hb : 0 ≤ B) (hj : 0 ≤ J) (hπ : 0 ≤ π) :
    Pack (standard e B J π) 0 := by
  rw [← packet_sum]
  refine pack_sum (fun a => .clear (standard_bal e ?_ ?_ ?_) (packet_misses _ _ _ _ _)) _
  · exact fun _ => ite_nonneg (hb _) le_rfl
  · exact fun _ => ite_nonneg (hj _) le_rfl
  · exact fun _ _ => ite_nonneg (hπ _ _) le_rfl

theorem standard_decomposition (hq : Circulation q) (hπ : Couples e q π) :
    q = standard e (back e q) (jump e q) π + remainder e q π 0 • circuit e := by
  refine flow_ext e ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, standard_diag, (circ_bal e).diag, hq.diag,
      smul_zero, add_zero]
  · intro i
    simpa [enter, vertex, standard, circuit] using (hπ.2.1 i).symm
  · intro i
    simpa [leave, vertex, standard, circuit] using (hπ.2.2 i).symm
  · intro i
    rw [← remainder_const hq hπ i]
    change forward e q i = forward e (standard _ _ _ _) i +
      remainder e q π i * circuit e (vertex e i) (vertex e (i+1))
    rw [standard_forward, circ_free, ite_eq_left rfl, mul_one, remainder]
    ring
  · intro i
    change jump e q i = jump e (standard _ _ _ _) i +
      remainder e q π 0 * circuit e (vertex e i) (vertex e (i+2))
    have h : i+2 ≠ i+1 := by revert i; decide
    rw [standard_jump, circ_free, ite_eq_right h, mul_zero, add_zero]
  · intro i
    change back e q i = back e (standard _ _ _ _) i +
      remainder e q π 0 * circuit e (vertex e i) (vertex e (i+3))
    have h : i+3 ≠ i+1 := by revert i; decide
    rw [standard_back, circ_free, ite_eq_right h, mul_zero, add_zero]


private theorem has_coupling (e : Order4) (hq : Circulation q) :
    ∃ π, Couples e q π := by
  let m := ∑ i, enter e q i
  have ha (i) : 0 ≤ enter e q i := hq.nonneg _ _
  have hb (i) : 0 ≤ leave e q i := hq.nonneg _ _
  have hm : 0 ≤ m := sum_nonneg fun _ _ => ha _
  have he : (∑ i, leave e q i) = m := by
    have h := hq.balance none
    rw [sum_labels e, sum_labels e] at h
    exact (add_left_cancel h).symm
  rcases hm.eq_or_lt with h | h
  · refine ⟨0, le_rfl, fun i => ?_, fun i => ?_⟩
    · have hi : enter e q i ≤ m := single_le_sum (fun j _ => ha j) (mem_univ i)
      simpa [routeIn] using (ha i).antisymm (hi.trans_eq h.symm)
    · have hi : leave e q i ≤ m := he ▸ single_le_sum (fun j _ => hb j) (mem_univ i)
      simpa [routeOut] using (hb i).antisymm (hi.trans_eq h.symm)
  refine ⟨fun i j => enter e q i * leave e q j / m,
    fun _ _ => div_nonneg (mul_nonneg (ha _) (hb _)) h.le, fun i => ?_, fun j => ?_⟩
  · rw [routeIn, ← sum_div, ← mul_sum, he, mul_div_cancel_right₀ _ h.ne']
  · rw [routeOut, ← sum_div, ← sum_mul, mul_div_cancel_left₀ _ h.ne']

private theorem routing_compact (e : Order4) (q : Flow) :
    IsCompact {π | Couples e q π} := by
  have hclosed : IsClosed {π | Couples e q π} := by
    have he : {π | Couples e q π} =
        Set.Ici 0 ∩ ((⋂ i, {π | routeIn π i = enter e q i}) ∩
          (⋂ i, {π | routeOut π i = leave e q i})) := by
      ext π; simp only [Couples, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
    rw [he]
    refine isClosed_Ici.inter (IsClosed.inter (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
      (isClosed_iInter fun i => isClosed_eq ?_ continuous_const))
    · unfold routeIn
      fun_prop
    · unfold routeOut
      fun_prop
  refine (isCompact_Icc (a := (0:Routing)) (b := fun i _ => enter e q i)).of_isClosed_subset
    hclosed fun π hp => ⟨hp.1, fun i j => ?_⟩
  exact (single_le_sum (fun k _ => hp.1 i k) (mem_univ j)).trans_eq (hp.2.1 i)

private theorem minimum_routing (e : Order4) (hq : Circulation q) :
    ∃ π, Couples e q π ∧ ∀ τ, Couples e q τ → remainder e q π 0 ≤ remainder e q τ 0 := by
  have h : Continuous (fun π => remainder e q π 0) := by
    have hl : Continuous (fun π : Routing => ∑ i, ∑ j,
        if traverses i j 0 then π i j else 0) := by
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      by_cases he : traverses i j 0
      · simp only [he, ite_true]; fun_prop
      · simp only [he, ite_false]; exact continuous_const
    exact continuous_const.sub (continuous_const.add hl)
  obtain ⟨π,hπ,hm⟩ := (routing_compact e q).exists_isMinOn (has_coupling e hq) h.continuousOn
  exact ⟨π,hπ,fun _ ht => hm ht⟩

private theorem remainder_add (e : Order4) (q r : Flow) (π τ : Routing) :
    remainder e (q+r) (π+τ) 0 = remainder e q π 0 + remainder e r τ 0 := by
  have hl : load (π+τ) 0 = load π 0 + load τ 0 := by
    unfold load
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : traverses i j 0 <;> simp [h]
  simp only [remainder, occupied, hl, forward, back, jump, Pi.add_apply]
  ring

private theorem remainder_scale (e : Order4) (q : Flow) (π : Routing) (t : ℝ) :
    remainder e (t • q) (t • π) 0 = t * remainder e q π 0 := by
  have hl : load (t • π) 0 = t * load π 0 := by
    unfold load
    simp only [mul_sum, mul_ite, mul_zero, Pi.smul_apply, smul_eq_mul]
  simp only [remainder, occupied, hl, forward, back, jump, Pi.smul_apply, smul_eq_mul]
  ring

/-- Every packing induces a routing whose residual is no greater than its
total four-cycle mass, for any prescribed cyclic order. -/
theorem Pack.routing (hp : Pack q u) (e : Order4) :
    ∃ π, Couples e q π ∧ remainder e q π 0 ≤ u := by
  induction hp with
  | @clear q hq hm =>
    obtain ⟨i,hi⟩ := hm e
    obtain ⟨π,hπ⟩ := has_coupling e hq
    refine ⟨π,hπ,?_⟩
    rw [← remainder_const hq hπ i, remainder, hi]
    exact sub_nonpos.mpr (occupied_nonneg (fun _ => hq.nonneg _ _) (fun _ => hq.nonneg _ _) hπ.1 i)
  | four f =>
    have hq := circ_bal f
    obtain ⟨π,hπ⟩ := has_coupling e hq
    refine ⟨π,hπ,?_⟩
    have h : forward e (circuit f) 0 ≤ 1 := by simp [forward, vertex, circuit]; split <;> simp
    exact (sub_le_self _ (occupied_nonneg (B := back e (circuit f)) (J := jump e (circuit f))
      (fun _ => hq.nonneg _ _) (fun _ => hq.nonneg _ _) hπ.1 0)).trans h
  | add _ _ ia ib =>
    obtain ⟨π,⟨hπ,h₁,h₂⟩,h₃⟩ := ia
    obtain ⟨τ,⟨hτ,h₄,h₅⟩,h₆⟩ := ib
    refine ⟨π+τ,⟨add_nonneg hπ hτ, fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [routeIn, Pi.add_apply, sum_add_distrib]; exact congrArg₂ (·+·) (h₁ i) (h₄ i)
    · simp only [routeOut, Pi.add_apply, sum_add_distrib]; exact congrArg₂ (·+·) (h₂ i) (h₅ i)
    · rw [remainder_add]; exact add_le_add h₃ h₆
  | @scale q u t ht _ ih =>
    obtain ⟨π,⟨hπ,h₁,h₂⟩,h₃⟩ := ih
    refine ⟨t • π,⟨fun _ _ => mul_nonneg ht (hπ _ _), fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [routeIn, Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact congrArg (t * ·) (h₁ i)
    · simp only [routeOut, Pi.smul_apply, smul_eq_mul, ← mul_sum]; exact congrArg (t * ·) (h₂ i)
    · rw [remainder_scale]; exact mul_le_mul_of_nonneg_left h₃ ht


private def posEdges (q : Flow) : Finset (Node × Node) :=
  univ.filter fun z => 0 < q z.1 z.2

private theorem Circulation.scale {a : ℝ} (h : Circulation q) (ha : 0 ≤ a) :
    Circulation (a • q) := by
  refine ⟨fun _ _ => mul_nonneg ha (h.nonneg _ _), ?_, ?_⟩
  · simp [h.diag]
  · intro x
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h.balance x]

private theorem peel (hq : Circulation q) (hm : ¬ Misses q) :
    ∃ (e : Order4) (t : ℝ) (r : Flow), 0 < t ∧ Circulation r ∧
      q = r + t • circuit e ∧ posEdges r ⊂ posEdges q := by
  unfold Misses at hm
  push Not at hm
  obtain ⟨e,he⟩ := hm
  obtain ⟨k,_,hk⟩ := exists_min_image univ (forward e q) univ_nonempty
  let t := forward e q k
  have ht : 0 < t := (show 0 ≤ forward e q k from hq.nonneg _ _).lt_of_ne (he k).symm
  have hb := (circ_bal e).scale ht.le
  let r := q - t • circuit e
  have hr : Circulation r := by
    refine ⟨?_, fun x => sub_eq_zero.mpr ((hq.diag x).trans (hb.diag x).symm), ?_⟩
    · intro x y
      change 0 ≤ q x y - t * circuit e x y
      apply sub_nonneg.mpr
      revert y
      refine every_free e (P := fun i => ∀ j, t * circuit e i j ≤ q i j) ?_ (fun i => ?_) x
      · intro j
        simpa [circuit] using (show 0 ≤ q none j from hq.nonneg _ _)
      · refine every_free e (P := fun j => t * circuit e (vertex e i) j ≤ q (vertex e i) j)
          (by simpa [circuit, vertex] using (show 0 ≤ q (vertex e i) none from hq.nonneg _ _))
          (fun j => ?_)
        rw [circ_free]
        by_cases hij : j = i+1
        · rw [hij, ite_eq_left rfl, mul_one]; exact hk i (mem_univ i)
        · rw [ite_eq_right hij, mul_zero]; exact hq.nonneg _ _
    · intro x
      simp only [r, Pi.sub_apply, sum_sub_distrib, hq.balance x, hb.balance x]
  refine ⟨e,t,r,ht,hr,(sub_add_cancel q (t • circuit e)).symm, ?_⟩
  have hs : posEdges r ⊆ posEdges q := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    exact (mem_filter.mp hz).2.trans_le (sub_le_self _ (hb.nonneg _ _))
  refine (ssubset_iff_of_subset hs).mpr ⟨(vertex e k, vertex e (k+1)),
    mem_filter.mpr ⟨mem_univ _,ht⟩, ?_⟩
  intro hz
  have heq : 0 < forward e q k - t * circuit e (vertex e k) (vertex e (k+1)) :=
    (mem_filter.mp hz).2
  rw [circ_free, ite_eq_left rfl, mul_one] at heq
  exact (lt_irrefl 0) (heq.trans_eq (sub_self _))

private theorem scaled_edges (q : Flow) {a : ℝ} (ha : 0 ≤ a) :
    posEdges (a • q) ⊆ posEdges q := by
  intro z hz
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact pos_of_mul_pos_right (show 0 < a * q z.1 z.2 from (mem_filter.mp hz).2) ha

/-- If every cyclic order has a nonpositive signed remainder, a convex
exchange removes a positive four-cycle from the unprocessed flow. Scaling
the remaining edges cannot enlarge their support. -/
theorem zero_of_routes (hq : Circulation q)
    (hall : ∀ e, ∃ π, Couples e q π ∧ remainder e q π 0 ≤ 0) : Pack q 0 := by
  suffices h : ∀ n : ℕ, ∀ g r : Flow, Pack g 0 → Circulation r →
      q = g + r → (posEdges r).card = n → Pack q 0 from
    h _ 0 q zero_pack hq (zero_add q).symm rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g r hg hr hqr hn
    by_cases hm : Misses r
    · rw [hqr]
      simpa only [add_zero] using hg.add (.clear hr hm)
    obtain ⟨e,t,s,ht,hs,hrs,hlt⟩ := peel hr hm
    obtain ⟨π,hπ,hπ0⟩ := hall e
    let T := remainder e q π 0
    let w := standard e (back e q) (jump e q) π
    have hw : Pack w 0 := standard_pack e (fun _ => hq.nonneg _ _)
      (fun _ => hq.nonneg _ _) hπ.1
    have hqw : q = w + T • circuit e := standard_decomposition hq hπ
    have hT : T ≤ 0 := hπ0
    have hd : 0 < t-T := sub_pos.mpr (hT.trans_lt ht)
    let a := -T / (t-T)
    let b := t / (t-T)
    have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hT) hd.le
    have hb : 0 ≤ b := div_nonneg ht.le hd.le
    have hab : a+b = 1 := by unfold a b; field_simp; ring
    have hc : a*t + b*T = 0 := by unfold a b; field_simp; ring
    have hlt' := (card_le_card (scaled_edges s ha)).trans_lt (card_lt_card hlt)
    refine ih _ (hlt'.trans_eq hn) (a • g + b • w) (a • s) ?_ (hs.scale ha) ?_ rfl
    · simpa only [mul_zero, add_zero] using (Pack.scale ha hg).add (Pack.scale hb hw)
    calc
      q = a • q + b • q := by rw [← add_smul, hab, one_smul]
      _ = a • (g + (s+t • circuit e)) + b • (w + T • circuit e) :=
        congrArg₂ (· + ·) (congrArg (a • ·) (hqr.trans (congrArg (g + ·) hrs)))
          (congrArg (b • ·) hqw)
      _ = a • g + b • w + a • s + (a*t + b*T) • circuit e := by
        simp only [smul_add, smul_smul, add_smul]; abel
      _ = _ := by rw [hc, zero_smul, add_zero]

private theorem optimal_route (hq : Circulation q) (hz : ¬ Pack q 0) :
    ∃ e π, Couples e q π ∧ (∀ τ, Couples e q τ → remainder e q π 0 ≤ remainder e q τ 0) ∧
      0 < remainder e q π 0 ∧ IsLeast {u | Pack q u} (remainder e q π 0) := by
  have hall : ¬ ∀ e, ∃ π, Couples e q π ∧ remainder e q π 0 ≤ 0 :=
    fun h => hz (zero_of_routes hq h)
  push Not at hall
  obtain ⟨e,he⟩ := hall
  obtain ⟨π,hπ,hmin⟩ := minimum_routing e hq
  let U := remainder e q π 0
  have hU : 0 < U := he π hπ
  have hdec := standard_decomposition hq hπ
  refine ⟨e,π,hπ,hmin,hU,?_,?_⟩
  · change Pack q U
    have hw : Pack (standard e (back e q) (jump e q) π) 0 :=
      standard_pack e (fun _ => hq.nonneg _ _) (fun _ => hq.nonneg _ _) hπ.1
    have h := hw.add (.scale hU.le (.four e))
    rw [mul_one, zero_add] at h
    exact hdec.symm ▸ h
  · intro t (ht : Pack q t)
    obtain ⟨τ,hτ,hle⟩ := ht.routing e
    exact (hmin τ hτ).trans hle

/-- Main standard-form theorem. The normal path masses are the entries of π;
the back and jump masses are exactly the corresponding *original* entries.
In particular forward i is used by the two triangles with indices i+1, i+2,
but only the first of those assigns it the predecessor bonus. -/
theorem fixed_normal_transfer (hq : Circulation q) :
    Pack q 0 ∨ ∃ (e : Order4) (π : Routing) (U : ℝ), 0 < U ∧
      IsLeast {u | Pack q u} U ∧ Couples e q π ∧
      q = standard e (back e q) (jump e q) π + U • circuit e ∧
      ∀ i, U ≤ forward e q i ∧ forward e q i = U +
        (back e q (i+1) + jump e q (i+1) + jump e q (i+2) + load π i) := by
  by_cases hz : Pack q 0
  · exact .inl hz
  obtain ⟨e,π,hπ,_,hU,hmin⟩ := optimal_route hq hz
  let U := remainder e q π 0
  refine .inr ⟨e,π,U,hU,hmin,hπ,standard_decomposition hq hπ,fun i => ?_⟩
  · have hi : forward e q i = U + occupied (back e q) (jump e q) π i :=
      (sub_eq_iff_eq_add.mp (remainder_const hq hπ i))
    exact ⟨(le_add_of_nonneg_right (occupied_nonneg (fun _ => hq.nonneg _ _)
      (fun _ => hq.nonneg _ _) hπ.1 i)).trans_eq hi.symm, hi⟩


open Matrix in
/-- Expand an allowed block by the Birkhoff theorem. New diagonal entries
only pad the row sums; they are deleted in the final cycle covers. -/
private theorem flow_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → V → ℝ) (hq : ∀ i j, 0 ≤ q i j)
    (hbal : ∀ i, (∑ j, q i j) = ∑ j, q j i) (hd : ∀ i, q i i = 0) :
    ∃ w : Equiv.Perm V → ℝ, (∀ σ, 0 ≤ w σ) ∧
      (∀ i j, q i j = ∑ σ, w σ * (if i ≠ j ∧ σ i = j then 1 else 0)) ∧
      ∀ σ, 0 < w σ → ∀ i, σ i ≠ i → 0 < q i (σ i) := by
  let row (i : V) := ∑ j, q i j
  let s := ∑ i, row i
  have hr (i : V) : 0 ≤ row i := sum_nonneg fun j _ => hq i j
  have hs : 0 ≤ s := sum_nonneg fun i _ => hr i
  have hslack (i : V) : 0 ≤ s - row i :=
    sub_nonneg.mpr (single_le_sum (fun k _ => hr k) (mem_univ i))
  let M : Matrix V V ℝ := Matrix.of fun i j => q i j + if i = j then s - row i else 0
  have hM : ∃ N ∈ doublyStochastic ℝ V, M = s • N := by
    rw [exists_mem_doublyStochastic_eq_smul_iff hs]
    refine ⟨fun i j => add_nonneg (hq i j) (ite_nonneg (hslack i) le_rfl), ?_, ?_⟩
    · intro i
      simp [M, sum_add_distrib, row]
    · intro j
      simp [M, sum_add_distrib, ← hbal j, row]
  obtain ⟨N, hN, heq⟩ := hM
  obtain ⟨a, ha, _, hdecomp⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hN
  let w (σ : Equiv.Perm V) := s * a σ
  have hw (σ) : 0 ≤ w σ := mul_nonneg hs (ha σ)
  have hsum (i j : V) : q i j = ∑ σ, w σ * (if i ≠ j ∧ σ i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst j; simp [hd]
    have h : M i j = (s • ∑ σ, a σ • σ.permMatrix ℝ) i j := by rw [hdecomp, heq]
    simpa [M, hij, Matrix.sum_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      w, mul_sum, mul_assoc, eq_comm] using h
  refine ⟨w, hw, hsum, fun σ hσ i hne => ?_⟩
  rw [hsum]
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun τ => w τ *
    (if i ≠ σ i ∧ τ i = σ i then 1 else 0))
    (fun τ _ => mul_nonneg (hw τ) (ite_nonneg zero_le_one le_rfl)) (mem_univ σ))
  simpa [hne.symm] using hσ

def cover (σ : Equiv.Perm Node) : Flow :=
  fun i j => if i ≠ j ∧ σ i = j then 1 else 0

/-- No positive-weight cover of a clear block can traverse the four free
vertices in a single cycle. This is the only cycle-length exclusion. -/
theorem clear_covers (hq : Circulation q) (hm : Misses q) :
    ∃ w : Equiv.Perm Node → ℝ, (∀ σ, 0 ≤ w σ) ∧
      (∀ i j, q i j = ∑ σ, w σ * cover σ i j) ∧
      ∀ σ, 0 < w σ → Misses (cover σ) := by
  obtain ⟨w,hw,he,hs⟩ := flow_decomposition q hq.nonneg hq.balance hq.diag
  refine ⟨w,hw,he,fun σ hσ e => ?_⟩
  obtain ⟨i,hi⟩ := hm e
  refine ⟨i,?_⟩
  unfold forward cover
  apply ite_eq_right
  rintro ⟨h₁,h₂⟩
  have hpos := hs σ hσ (vertex e i) (h₂.trans_ne h₁.symm)
  rw [h₂] at hpos
  exact hpos.ne' hi


private theorem cover_bal (σ : Equiv.Perm Node) : Circulation (cover σ) := by
  refine ⟨fun _ _ => ite_nonneg zero_le_one le_rfl, fun i => by simp [cover], fun i => ?_⟩
  have hr (y : Node) : cover σ i y = (if σ i = y then 1 else 0 : ℝ) -
      (if i = y then (if σ i = i then 1 else 0) else 0) := by
    by_cases h : i = y
    · subst y; simp [cover]
    · simp [cover,h]
  have hc (x : Node) : cover σ x i = (if σ x = i then 1 else 0 : ℝ) -
      (if x = i then (if σ i = i then 1 else 0) else 0) := by
    by_cases h : x = i
    · subst x; simp [cover]
    · simp [cover,h]
  rw [sum_congr rfl (fun y _ => hr y), sum_congr rfl (fun x _ => hc x),
    sum_sub_distrib, sum_sub_distrib]
  have hcol : (∑ x, if σ x = i then 1 else 0 : ℝ) = 1 := by
    simpa using Equiv.sum_comp σ (fun x => if x = i then (1:ℝ) else 0)
  simp [hcol]

private theorem cover_eq_circuit {σ : Equiv.Perm Node}
    (hs : ∀ i, σ (vertex e i) = vertex e (i+1)) : cover σ = circuit e := by
  have hnone : σ none = none := by
    cases hσ : σ none with
    | none => rfl
    | some j =>
      obtain ⟨i,rfl⟩ := e.surjective j
      have h' := hs (i+3)
      rw [(cycle_ids i).2.2.1] at h'
      exact False.elim (by cases σ.injective (hσ.trans h'.symm))
  have hh (i j) : cover σ (vertex e i) (vertex e j) = circuit e (vertex e i) (vertex e j) := by
    rw [circ_free, cover, hs]
    by_cases hj : j = i+1
    · subst j
      have hne : vertex e i ≠ vertex e (i+1) :=
        fun h => (cycle_ids i).2.2.2.2.1 (e.injective (Option.some.inj h.symm))
      rw [ite_eq_left ⟨hne,rfl⟩, ite_eq_left rfl]
    · simp [vertex,hj,Ne.symm hj]
  refine flow_ext e ?_ ?_ ?_ (fun i => hh i _) (fun i => hh i _) (fun i => hh i _)
  · intro i; rw [(cover_bal σ).diag, (circ_bal e).diag]
  · intro i; simp [cover, enter, hnone, vertex, circuit]
  · intro i; unfold leave cover; rw [hs]; simp [vertex, circuit]

private theorem full_cover {σ : Equiv.Perm Node} (h : ¬ Misses (cover σ)) :
    ∃ e, cover σ = circuit e := by
  unfold Misses at h
  push Not at h
  obtain ⟨e,he⟩ := h
  refine ⟨e, cover_eq_circuit fun i => ?_⟩
  by_contra hx
  exact he i (ite_eq_right (fun h => hx h.2))

private theorem no_miss (e : Order4) : ¬ Misses (circuit e) := by
  intro h
  obtain ⟨i,hi⟩ := h e
  rw [forward, circ_free, ite_eq_left rfl] at hi
  exact one_ne_zero hi

private theorem circuit_cover (e : Order4) :
    ∃ σ : Equiv.Perm Node, cover σ = circuit e := by
  refine ⟨Equiv.optionCongr ((e.symm.trans (Equiv.addRight 1)).trans e),
    cover_eq_circuit fun i => ?_⟩
  change some (e (e.symm (e i)+1)) = some (e (i+1))
  rw [e.symm_apply_apply]

open Classical in
/-- Mass of precisely an internal four-cycle in a permutation cover.
Normal cycles and shorter internal cycles have zero fee. -/
def mass (σ : Equiv.Perm Node) : ℝ := if Misses (cover σ) then 0 else 1

/-- No relaxation of the minimization problem: admissible weights are
exactly nonnegative combinations of simple-cycle covers with fixed points
deleted. A single simple cycle can be padded by fixed points. -/
theorem pack_iff_covers :
    Pack q u ↔ ∃ w : Equiv.Perm Node → ℝ, (∀ σ, 0 ≤ w σ) ∧
      (∀ i j, q i j = ∑ σ, w σ * cover σ i j) ∧ (∑ σ, w σ * mass σ) = u := by
  classical
  constructor
  · intro hp
    induction hp with
    | clear hq hm =>
      obtain ⟨w,hw,he,hc⟩ := clear_covers hq hm
      refine ⟨w,hw,he,sum_eq_zero fun σ _ => ?_⟩
      rcases (hw σ).eq_or_lt with h | h
      · rw [← h,zero_mul]
      · rw [mass, ite_eq_left (hc σ h),mul_zero]
    | four e =>
      obtain ⟨σ,hσ⟩ := circuit_cover e
      refine ⟨fun τ => if τ = σ then 1 else 0, fun _ => ite_nonneg zero_le_one le_rfl,
        fun i j => ?_, ?_⟩
      · simp [ite_mul,hσ]
      · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
        rw [mass, hσ, ite_eq_right (no_miss e)]
    | add _ _ ia ib =>
      obtain ⟨w,hw,he,hc⟩ := ia
      obtain ⟨v,hv,hf,hd⟩ := ib
      refine ⟨w+v,fun _ => add_nonneg (hw _) (hv _),fun i j => ?_,?_⟩
      · simp only [Pi.add_apply, add_mul, sum_add_distrib, he i j, hf i j]
      · simp only [Pi.add_apply, add_mul, sum_add_distrib, hc, hd]
    | @scale q u t ht _ ih =>
      obtain ⟨w,hw,he,hc⟩ := ih
      refine ⟨fun σ => t*w σ,fun _ => mul_nonneg ht (hw _), fun i j => ?_,?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, he, mul_sum, mul_assoc]
      · rw [← hc]; simp only [mul_sum,mul_assoc]
  · rintro ⟨w,hw,he,hu⟩
    have hp (σ : Equiv.Perm Node) : Pack (cover σ) (mass σ) := by
      unfold mass
      split
      · rename_i h; exact .clear (cover_bal σ) h
      · rename_i h
        obtain ⟨e,hσ⟩ := full_cover h
        rw [hσ]; exact .four e
    have key (s : Finset (Equiv.Perm Node)) :
        Pack (∑ σ ∈ s, w σ • cover σ) (∑ σ ∈ s, w σ * mass σ) := by
      induction s using Finset.induction_on with
      | empty => simpa only [sum_empty] using zero_pack
      | @insert σ s hσ ih =>
        rw [sum_insert hσ, sum_insert hσ]
        exact (Pack.scale (hw σ) (hp σ)).add ih
    have hq : q = ∑ σ, w σ • cover σ := by
      funext i j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, he]
    rw [hq, ← hu]
    exact key _


/-- The infimum in the fixed-normal problem is attained, including when
there is no compulsory mass. -/
theorem minimum_four_mass (hq : Circulation q) :
    ∃ U, IsLeast {u | Pack q u} U := by
  rcases fixed_normal_transfer hq with h | ⟨_,_,U,_,hu,_⟩
  · exact ⟨0,h,fun _ h' => Pack.nonneg h'⟩
  · exact ⟨U,hu⟩

/-- A single jump j is closed by its two designated forward edges
j+2→j+3 and j+3→j. Hence the incoming-edge bonus belongs only to j+3.
All other forward, reverse and normal edges have zero weight in this packet. -/
theorem jump_triangle (e : Order4) (j : Fin 4) :
    let q := standard e 0 (Pi.single j 1) 0
    (∀ i, jump e q i = if i = j then 1 else 0) ∧
    (∀ i, forward e q i = if i = j+2 ∨ i = j+3 then 1 else 0) ∧
    (∀ i, back e q i = 0 ∧ enter e q i = 0 ∧ leave e q i = 0) := by
  intro q
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simp [q,Pi.single_apply]
  · have he : ∀ i j : Fin 4, i+1 = j ↔ i = j+3 := by decide
    have hf : ∀ i j : Fin 4, i+2 = j ↔ i = j+2 := by decide
    have hne : j+3 ≠ j+2 := (cycle_ids j).2.2.2.2.2.2.2.2.2
    simp only [q, standard_forward, occupied, Pi.zero_apply, Pi.single_apply, load,
      ite_self, sum_const_zero, zero_add, add_zero, he i j, hf i j]
    by_cases h : i = j+3
    · subst i; simp [hne]
    · simp [h]
  · simp [q,routeIn,routeOut]


/-- Scalar score Λ of exception.md §3 in the four-free-point case. -/
def score (e : Order4) (q : Flow) :=
  ∑ i, (forward e q i - back e q i - 2 * jump e q i)

/-- Total directed path length in the chosen normal coupling. -/
def travel (π : Routing) :=
  ∑ i, ∑ j, π i j * ((j-i).val : ℝ)

private theorem load_sum (π : Routing) : ∑ r, load π r = travel π := by
  have count : ∀ i j : Fin 4,
      (∑ r, if traverses i j r then 1 else 0 : ℕ) = (j-i).val := by decide
  unfold load travel
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← count i j, Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun r _ => by by_cases h : traverses i j r <;> simp [h]

theorem transport_identity (hq : Circulation q) (hπ : Couples e q π) :
    4 * remainder e q π 0 = score e q - travel π := by
  have hs (f : Fin 4 → ℝ) (j : Fin 4) : (∑ i, f (i+j)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight j) f
  calc
    _ = ∑ i, remainder e q π i := by simp [remainder_const hq hπ]
    _ = _ := by
      simp only [score, remainder, occupied, sum_add_distrib, sum_sub_distrib, hs, load_sum,
        ← mul_sum]
      ring

/-- In the positive branch the maximizing normal pairing attains
4U = Λ − T, and U is the actual minimum over packings, not a signed estimate. -/
theorem forced_transport (hq : Circulation q) (hz : ¬ Pack q 0) :
    ∃ (e : Order4) (π : Routing) (U : ℝ), 0 < U ∧
      IsLeast {u | Pack q u} U ∧ Couples e q π ∧
      (∀ τ, Couples e q τ → travel τ ≤ travel π) ∧
      4 * U = score e q - travel π ∧
      q = standard e (back e q) (jump e q) π + U • circuit e := by
  obtain ⟨e,π,hπ,hmin,hU,hle⟩ := optimal_route hq hz
  refine ⟨e,π,_,hU,hle,hπ,?_,transport_identity hq hπ,standard_decomposition hq hπ⟩
  · intro τ hτ
    linarith only [transport_identity hq hπ, transport_identity hq hτ, hmin τ hτ]


/-- Reduction from any five labels and any fixed normal. No restriction
is made on which point is distinguished. -/
theorem label_normal {V : Type*} [Fintype V] (hV : Fintype.card V = 5)
    (k : V) (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hd : ∀ i, w i i = 0)
    (hb : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    ∃ f : Node ≃ V, f none = k ∧ Circulation (fun i j => w (f i) (f j)) := by
  classical
  let d : Node ≃ V := Fintype.equivOfCardEq (by simp [Node, hV])
  let f := d.trans (Equiv.swap (d none) k)
  refine ⟨f,Equiv.swap_apply_left _ _,fun _ _ => hw _ _,fun _ => hd _,fun x => ?_⟩
  exact (Equiv.sum_comp f (w (f x))).trans
    ((hb (f x)).trans (Equiv.sum_comp f (fun j => w j (f x))).symm)

end JointEntropy.Five

