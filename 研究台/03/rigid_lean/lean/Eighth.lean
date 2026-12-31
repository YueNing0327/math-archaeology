/-
SPDX-License-Identifier: Apache-2.0
Equal cell histograms and two-label list decoding: sharp 1/8 oscillation.
-/
import Mathlib

open Finset
noncomputable section
namespace ProjectionEighth

variable {ι : Type*} [Fintype ι]

def potential (t x : ℝ) : ℝ :=
  min (6*x) (min (4*x+2*t) (min (2*x+6*t) (12*t)))

theorem pointwise {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    8 * (max (x+t) y - max x (y+t)) ≤ x+y+t + potential t x - potential t y := by
  have m := le_max_left x (y+t)
  have n := le_max_right x (y+t)
  have u : potential t y ≤ 6*y := min_le_left _ _
  have v : potential t y ≤ 4*y+2*t := min_le_of_right_le (min_le_left _ _)
  have w : potential t y ≤ 2*y+6*t :=
    min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have z : potential t y ≤ 12*t :=
    min_le_of_right_le (min_le_of_right_le (min_le_right _ _))
  rcases le_total y (x+t) with h|h
  · rw [max_eq_left h]
    suffices 8 * (x+t - max x (y+t)) + potential t y - (x+y+t) ≤ potential t x by
      linarith only [this]
    exact le_min (by linarith only [m,n,u,hy])
      (le_min (by linarith only [m,n,u])
        (le_min (by linarith only [m,n,v]) (by linarith only [m,n,w])))
  · rw [max_eq_right h]
    have nonneg : 0 ≤ potential t x := by
      unfold potential
      simp only [le_min_iff]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
    linarith only [n,w,z,hx,nonneg]

def hitsA (a b : ι → ℝ) (t : ℝ) := ∑ i, max (a i) (b i+t)
def hitsB (a b : ι → ℝ) (t : ℝ) := ∑ i, max (a i+t) (b i)
def mass (a b : ι → ℝ) (t : ℝ) := ∑ i, (a i+b i+t)

theorem one_sided {a b : ι → ℝ} {t : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t)
    (h : (∑ i, potential t (a i)) = ∑ i, potential t (b i)) :
    8 * (hitsB a b t - hitsA a b t) ≤ mass a b t := by
  have r := sum_le_sum (s := (univ : Finset ι)) fun i _ => pointwise (ha i) (hb i) ht
  rw [← mul_sum, sum_sub_distrib, sum_sub_distrib, sum_add_distrib, h, add_sub_cancel_right] at r
  exact r

/-- With a row reindexing, hit rates can differ by at most 1/8. No division,
so this includes zero mass, a zero shift, and an empty set of rows. -/
theorem perm_bound {a b : ι → ℝ} {t : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t)
    (e : Equiv.Perm ι) (he : ∀ i, a (e i) = b i) :
    8 * |hitsA a b t - hitsB a b t| ≤ mass a b t := by
  have hp : (∑ i, potential t (a i)) = ∑ i, potential t (b i) := by
    simpa only [he] using (Equiv.sum_comp e (fun i => potential t (a i))).symm
  have up := one_sided hb ha ht hp.symm
  have dn := one_sided ha hb ht hp
  have h₁ : hitsA b a t = hitsB a b t := by simp [hitsA, hitsB, max_comm]
  have h₂ : hitsB b a t = hitsA a b t := by simp [hitsA, hitsB, max_comm]
  have h₃ : mass b a t = mass a b t := by simp [mass, add_comm]
  rw [h₁,h₂,h₃] at up
  rcases le_total (hitsA a b t) (hitsB a b t) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact dn
  · rwa [abs_of_nonneg (sub_nonneg.mpr h)]

/-- Cancellation of a nonzero translation on finite histograms. -/
theorem cancel_shift {s r : Multiset ℝ} {t : ℝ} (ht : 0 < t)
    (h : s + r.map (·+t) = s.map (·+t) + r) : s = r := by
  classical
  let D := (s+r).toFinset.filter (fun x => s.count x ≠ r.count x)
  have mem {x : ℝ} (hx : s.count x ≠ r.count x) : x ∈ D := by
    refine mem_filter.mpr ⟨?_,hx⟩
    rw [Multiset.mem_toFinset, Multiset.mem_add]
    by_contra! hu
    exact hx ((Multiset.count_eq_zero_of_notMem hu.1).trans
      (Multiset.count_eq_zero_of_notMem hu.2).symm)
  apply Multiset.ext.mpr
  intro z
  by_contra hz
  have hD : D.Nonempty := ⟨_,mem hz⟩
  let x := D.max' hD
  have nx := (mem_filter.mp (D.max'_mem hD)).2
  have q := congrArg (Multiset.count (x+t)) h
  have inj : Function.Injective (fun y : ℝ => y+t) := fun _ _ h' => add_right_cancel h'
  rw [Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ inj,
    Multiset.count_map_eq_count' _ _ inj] at q
  have hx : s.count x ≠ r.count x := nx
  have diff : s.count (x+t) ≠ r.count (x+t) := by omega
  exact not_le_of_gt (lt_add_of_pos_right x ht) (D.le_max' _ (mem diff))

def hist (a : ι → ℝ) : Multiset ℝ := (univ : Finset ι).val.map a

theorem perm_of_hist {a b : ι → ℝ} (h : hist a = hist b) :
    ∃ e : Equiv.Perm ι, ∀ i, a (e i) = b i := by
  classical
  have fib (z : ℝ) : Fintype.card {i // b i = z} = Fintype.card {i // a i = z} := by
    have q := congrArg (Multiset.count z) h.symm
    rw [hist, hist, Multiset.count_map, Multiset.count_map] at q
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [eq_comm, Finset.card, Finset.filter_val] using q
  let e := fun z => Fintype.equivOfCardEq (fib z)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

/-- The input to the bound is equality of the full cell histograms only,
not a separate assumption on the two columns. -/
theorem histogram_bound {a b : ι → ℝ} {t : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 ≤ t)
    (h : hist a + hist (fun i => b i+t) = hist (fun i => a i+t) + hist b) :
    8 * |hitsA a b t - hitsB a b t| ≤ mass a b t := by
  rcases ht.eq_or_lt with h0|hp
  · subst t
    have hm : 0 ≤ mass a b 0 := sum_nonneg fun i _ => by
      exact add_nonneg (add_nonneg (ha i) (hb i)) le_rfl
    simpa [hitsA,hitsB] using hm
  have eq : hist a = hist b := cancel_shift hp (by
    simpa only [hist, Multiset.map_map, Function.comp_def] using h)
  obtain ⟨e,he⟩ := perm_of_hist eq
  exact perm_bound ha hb ht e he

def lhs : Fin 4 → ℝ := ![1,2,3,0]
def rhs : Fin 4 → ℝ := ![0,1,2,3]

theorem sharp :
    (∀ i, 0 ≤ lhs i ∧ 0 ≤ rhs i) ∧
    (∃ e : Equiv.Perm (Fin 4), ∀ i, lhs (e i) = rhs i) ∧
    hitsA lhs rhs 1 = 10 ∧ hitsB lhs rhs 1 = 12 ∧ mass lhs rhs 1 = 16 ∧
    8 * |hitsA lhs rhs 1 - hitsB lhs rhs 1| = mass lhs rhs 1 := by
  refine ⟨?_, ⟨Equiv.addRight 3,?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [lhs, rhs]
  · intro i
    fin_cases i <;> rfl
  · norm_num [hitsA, hitsB, mass, Fin.sum_univ_succ, lhs, rhs, max_def]

end ProjectionEighth
