import Fawzi.BCells
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Monomial separation for the symmetric Gram parametrization.

An undirected edge contributes both orientations. Its pairing functional is
therefore symmetric. Counting the two opposite rectangles at every pair of
thresholds proves pointwise minimality of the upper-right counts; summing
and then differencing these counts gives both the weight and its rigidity. -/

namespace Fawzi.B
open Finset

variable {m : ℕ}

def endpointCount (d : Cell m →₀ ℕ) (i : Fin m) : ℕ :=
  ∑ a : Cell m, d a * ((if a.val.1 = i then 1 else 0) + (if a.val.2 = i then 1 else 0))

def pairingCost (d : Cell m →₀ ℕ) : ℕ :=
  ∑ a : Cell m, d a * a.val.1.val * a.val.2.val

namespace EdgePair

def mass (d : Cell m →₀ ℕ) (f g : Fin m → ℕ) : ℕ :=
  ∑ a : Cell m, d a * (f a.val.1 * g a.val.2 + f a.val.2 * g a.val.1)

def tail (i : ℕ) (a : Fin m) : ℕ := if i ≤ a.val then 1 else 0
def head (i : ℕ) (a : Fin m) : ℕ := if a.val < i then 1 else 0
def atom (i a : Fin m) : ℕ := if a = i then 1 else 0

variable {d e : Cell m →₀ ℕ}

theorem mass_comm (d : Cell m →₀ ℕ) (f g : Fin m → ℕ) :
    mass d f g = mass d g f := by
  exact sum_congr rfl fun _ _ => by ring

theorem mass_add (d : Cell m →₀ ℕ) (f g k : Fin m → ℕ) :
    mass d (f + g) k = mass d f k + mass d g k := by
  rw [mass, mass, mass, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring

theorem mass_sum (d : Cell m →₀ ℕ) (s : Finset ℕ) (f : ℕ → Fin m → ℕ) (k : Fin m → ℕ) :
    mass d (∑ i ∈ s, f i) k = ∑ i ∈ s, mass d (f i) k := by
  simp only [mass, Finset.sum_apply, sum_mul, ← sum_add_distrib, mul_sum]
  rw [sum_comm]

theorem margin (d : Cell m →₀ ℕ) (f : Fin m → ℕ) :
    mass d f (tail 0) = ∑ i, f i * endpointCount d i := by
  simp only [endpointCount, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [tail, Nat.zero_le, ite_true, mul_one, mul_add, sum_add_distrib]
  simp [mul_comm]

theorem tail_head (i : ℕ) :
    (@tail m i + head i) = tail 0 := by
  funext a
  simp only [Pi.add_apply, tail, head]
  split_ifs <;> omega

theorem inclusion_exclusion (d : Cell m →₀ ℕ) (i j : ℕ) :
    mass d (tail i) (tail j) + mass d (tail 0) (tail 0) =
    mass d (tail i) (tail 0) + mass d (tail j) (tail 0) + mass d (head i) (head j) := by
  have H (f : Fin m → ℕ) (k : ℕ) :
      mass d f (tail 0) = mass d f (tail k) + mass d f (head k) := by
    rw [mass_comm, ← tail_head k, mass_add, mass_comm, mass_comm d (head _)]
  have hji := H (tail j) i
  rw [mass_comm d (tail j) (tail i), mass_comm d (tail j) (head i)] at hji
  have hall : mass d (tail 0) (tail 0) = mass d (tail i) (tail 0) + mass d (head i) (tail 0) := by
    exact (congrArg (fun f => mass d f (tail 0)) (tail_head i)).symm.trans
      (mass_add d _ _ _)
  have hhead := H (head i) j
  omega


theorem extremal (hd : ∀ a ∈ d.support, ∀ b ∈ d.support,
    a.val.1 < b.val.1 → b.val.2 ≤ a.val.2) (i j : ℕ) :
    mass d (tail i) (tail j) = 0 ∨ mass d (head i) (head j) = 0 := by
  by_contra! hn
  obtain ⟨a, _, ha⟩ := exists_ne_zero_of_sum_ne_zero hn.2
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hn.1
  have ha' : a ∈ d.support := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul ha)
  have hb' : b ∈ d.support := Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hb)
  have lo : (a.val.1.val < i ∧ a.val.2.val < j) ∨
      (a.val.2.val < i ∧ a.val.1.val < j) := by
    have hh := right_ne_zero_of_mul ha
    simp only [head] at hh
    split_ifs at hh <;> omega
  have hi : (i ≤ b.val.1.val ∧ j ≤ b.val.2.val) ∨
      (i ≤ b.val.2.val ∧ j ≤ b.val.1.val) := by
    have hh := right_ne_zero_of_mul hb
    simp only [tail] at hh
    split_ifs at hh <;> omega
  have haord := a.property
  have hbord := b.property
  have h := hd a ha' b hb'
  omega

theorem threshold_bound (h : ∀ i, endpointCount d i = endpointCount e i)
    (hd : ∀ a ∈ d.support, ∀ b ∈ d.support,
      a.val.1 < b.val.1 → b.val.2 ≤ a.val.2) (i j : ℕ) :
    mass d (tail i) (tail j) ≤ mass e (tail i) (tail j) := by
  have hm (k : ℕ) : mass d (tail k) (tail 0) = mass e (tail k) (tail 0) := by
    simp only [margin, h]
  have hd' := inclusion_exclusion d i j
  have he' := inclusion_exclusion e i j
  rw [hm 0, hm i, hm j] at hd'
  have hext := extremal hd i j
  omega

theorem val_decomp : (Fin.val : Fin m → ℕ) =
    ∑ k ∈ range m, tail (k + 1) := by
  funext i
  rw [Finset.sum_apply]
  simp only [tail, Nat.succ_le_iff, sum_boole, Nat.cast_id]
  have h : {k ∈ range m | k < i.val} = range i.val := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [h, card_range]

theorem cost_identity (d : Cell m →₀ ℕ) :
    2 * pairingCost d =
      ∑ i ∈ range m, ∑ j ∈ range m, mass d (tail (i+1)) (tail (j+1)) := by
  have hf : 2 * pairingCost d = mass d Fin.val Fin.val := by
    rw [pairingCost, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [hf, val_decomp, mass_sum]
  exact sum_congr rfl fun i _ => by
    rw [mass_comm, mass_sum]
    exact sum_congr rfl fun j _ => mass_comm _ _ _

theorem atom_decomp (i : Fin m) : atom i + tail (i.val + 1) = tail i.val := by
  funext k
  simp only [Pi.add_apply, atom, tail]
  split_ifs <;> omega

theorem recover_margin (h : ∀ i, endpointCount d i = endpointCount e i)
    (heq : ∀ i ∈ range m, ∀ j ∈ range m,
      mass d (tail (i+1)) (tail (j+1)) = mass e (tail (i+1)) (tail (j+1))) :
    ∀ i ≤ m, ∀ j ≤ m, mass d (tail i) (tail j) = mass e (tail i) (tail j) := by
  intro i hi j hj
  cases i with
  | zero => rw [mass_comm, mass_comm e]; simp only [margin, h]
  | succ i =>
    cases j with
    | zero => simp only [margin, h]
    | succ j => exact heq i (mem_range.mpr hi) j (mem_range.mpr hj)

theorem recover_atom (h : ∀ i ≤ m, ∀ j ≤ m,
    mass d (tail i) (tail j) = mass e (tail i) (tail j)) (i j : Fin m) :
    mass d (atom i) (atom j) = mass e (atom i) (atom j) := by
  have H (k : ℕ) (hk : k ≤ m) : mass d (atom i) (tail k) = mass e (atom i) (tail k) := by
    have h1 := h i.val i.isLt.le k hk
    have h2 := h (i.val+1) i.isLt k hk
    rw [← atom_decomp i, mass_add, mass_add, h2] at h1
    exact Nat.add_right_cancel h1
  have h1 := H j.val j.isLt.le
  have h2 := H (j.val+1) j.isLt
  rw [mass_comm, mass_comm e, ← atom_decomp j, mass_add, mass_add,
     mass_comm d (tail _), mass_comm e (tail _), h2] at h1
  rw [mass_comm, mass_comm e]
  exact Nat.add_right_cancel h1

theorem atom_count (d : Cell m →₀ ℕ) (a : Cell m) :
    mass d (atom a.val.1) (atom a.val.2) =
      d a * (1 + if a.val.1 = a.val.2 then 1 else 0) := by
  rw [mass, sum_eq_single a]
  · by_cases he : a.val.1 = a.val.2
    · simp [atom, he]
    · simp [atom, he, Ne.symm he]
  · intro b _ hne
    have hneq : ¬(b.val.1 = a.val.1 ∧ b.val.2 = a.val.2) := fun h =>
      hne (Subtype.ext (Prod.ext h.1 h.2))
    have hneq' : ¬(b.val.2 = a.val.1 ∧ b.val.1 = a.val.2) := by
      have ha := a.property
      have hb := b.property
      omega
    simp only [atom]
    split_ifs <;> simp_all
  · simp

theorem recover (h : ∀ i, endpointCount d i = endpointCount e i)
    (heq : ∀ i ∈ range m, ∀ j ∈ range m,
      mass d (tail (i+1)) (tail (j+1)) = mass e (tail (i+1)) (tail (j+1))) :
    d = e := by
  ext a
  have hh := recover_atom (recover_margin h heq) a.val.1 a.val.2
  rw [atom_count, atom_count] at hh
  split at hh <;> omega

end EdgePair

open EdgePair

/-- With fixed endpoint multiplicities a nested pairing uniquely minimizes cost. -/
theorem pairing_optimal {d e : Cell m →₀ ℕ}
    (h : ∀ i, endpointCount d i = endpointCount e i)
    (hd : ∀ a ∈ d.support, ∀ b ∈ d.support, a.val.1 < b.val.1 → b.val.2 ≤ a.val.2) :
    pairingCost d ≤ pairingCost e ∧ (pairingCost d = pairingCost e → d = e) := by
  have hs (i : ℕ) (_hi : i ∈ range m) :
      (∑ j ∈ range m, mass d (tail (i+1)) (tail (j+1))) ≤
      ∑ j ∈ range m, mass e (tail (i+1)) (tail (j+1)) :=
    sum_le_sum fun _ _ => threshold_bound h hd _ _
  constructor
  · have H := sum_le_sum hs
    rw [← cost_identity d, ← cost_identity e] at H
    omega
  · intro he
    apply recover h
    have H := (sum_eq_sum_iff_of_le hs).mp (by rw [← cost_identity d, ← cost_identity e, he])
    intro i hi
    exact (sum_eq_sum_iff_of_le fun j _ => threshold_bound h hd (i+1) (j+1)).mp (H i hi)

end Fawzi.B
