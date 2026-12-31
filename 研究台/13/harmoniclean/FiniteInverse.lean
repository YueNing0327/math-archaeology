/-
SPDX-License-Identifier: Apache-2.0
Newton inversion of the minimum-rank transform. Every truncated harmonic
Gibbs law is realized exactly by a mixture of finite uniform lists.
-/
import CompleteDifferences

open Finset RankRead RankRead.Law
noncomputable section
namespace HarmonicMenu

/-- Finite Newton expansion at the right endpoint. -/
theorem newton (f : ℕ → ℝ) (a m : ℕ) :
    f a = ∑ k ∈ range (m+1), (m.choose k : ℝ) * gap f k (a+m-k) := by
  induction m generalizing a f with
  | zero => simp [gap]
  | succ m ih =>
    let g := fun i => f i - f (i+1)
    let A := fun k => (m.choose k : ℝ) * gap f k (a+1+m-k)
    let B := fun k => (m.choose k : ℝ) * gap g k (a+m-k)
    have ha : f (a+1) = ∑ k ∈ range (m+2), A k := by
      rw [sum_range_succ, ih f (a+1)]
      simp only [A, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul,
        add_zero]
    have hb := ih g a
    have he : f a = f (a+1) + g a := by unfold g; ring
    refine Eq.trans he ?_
    rw [ha,hb, sum_range_succ' A, sum_range_succ' (fun k => ((m+1).choose k : ℝ) *
      gap f k (a+(m+1)-k))]
    change ((∑ k ∈ range (m+1), A (k+1)) + A 0 + ∑ k ∈ range (m+1), B k) = _
    rw [add_right_comm,← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      unfold A B g
      rw [← gap_diff, Nat.choose_succ_succ, Nat.cast_add,
        show a+1+m-(k+1) = a+(m+1)-(k+1) by omega,show a+(m+1)-(k+1) = a+m-k by omega,
        Nat.succ_eq_add_one k]
      ring
    · simp only [A,Nat.choose_zero_right,Nat.add_right_comm a 1 m,Nat.add_assoc a m 1]

/-- Inverse coefficient for size k+1 in an n-label model. -/
def raw (n : ℕ) (f : ℕ → ℝ) (k : Fin n) :=
  (n.choose (k.val+1) : ℝ) * gap f k.val (n-1-k.val)

theorem raw_nonneg {n : ℕ} {f : ℕ → ℝ} (hc : CM (n-1) f) (k : Fin n) :
    0 ≤ raw n f k :=
  mul_nonneg (Nat.cast_nonneg _) (hc _ _ (by have := k.isLt; omega))

theorem invert {n : ℕ} (f : ℕ → ℝ) (j : Fin n) :
    ∑ k, raw n f k * RankRead.B k j = f j.val := by
  let m := n - 1 - j.val
  let u := fun k => (m.choose k : ℝ) * gap f k (n-1-k)
  calc
    _ = ∑ k : Fin n, u k.val := by
      refine sum_congr rfl fun k _ => ?_
      have hk : 0 < (n.choose (k.val+1) : ℝ) := by exact_mod_cast Nat.choose_pos k.isLt
      unfold raw RankRead.B u m
      rw [mul_right_comm, mul_div_cancel₀ _ hk.ne']
    _ = ∑ k ∈ range (m+1), u k := by
      rw [Fin.sum_univ_eq_sum_range]
      refine (sum_subset (range_subset_range.mpr (by unfold m; omega)) ?_).symm
      intro k _ hk
      have h : m < k := by have := not_lt.mp (mt mem_range.mpr hk); omega
      simp only [u,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
    _ = _ := by
      have he := newton f j.val m
      rw [show j.val + m = n-1 by unfold m;omega] at he
      exact he.symm

theorem raw_total {n : ℕ} (f : ℕ → ℝ) (p : Law (Fin n))
    (hp : ∀ i, p.mass i = f i.val) : ∑ k, raw n f k = 1 := by
  calc
    _ = ∑ k, ∑ j, raw n f k * (rankLayer k).mass j := by
      simp only [← mul_sum,total,mul_one]
    _ = ∑ j, p.mass j := by
      rw [sum_comm]
      simp only [rankLayer_mass, invert, hp]
    _ = _ := p.total

def inverse {n : ℕ} (p : Law (Fin n)) (f : ℕ → ℝ)
    (hp : ∀ i, p.mass i = f i.val) (hc : CM (n-1) f) : Law (Fin n) :=
  ⟨raw n f,raw_nonneg hc,raw_total f p hp⟩

theorem profile_inverse {n : ℕ} (p : Law (Fin n)) (f : ℕ → ℝ)
    (hp : ∀ i, p.mass i = f i.val) (hc : CM (n-1) f) :
    profile (inverse p f hp hc) = p := by
  ext j
  rw [profile_mass,hp]
  exact invert f j

def finiteWeight (n : ℕ) (l : ℝ) (i : ℕ) := (part n l)⁻¹ * term l i

theorem weightCM {n : ℕ} [NeZero n] {l : ℝ} (hl : 0 ≤ l) :
    CM (n-1) (finiteWeight n l) := by
  intro k j hj
  unfold finiteWeight
  rw [gap_scale]
  exact mul_nonneg (inv_nonneg.mpr (part_pos (npos n) _).le) (cm_term hl _ _ _ hj)

theorem thermal_mass {n : ℕ} [NeZero n] (l : ℝ) (i : Fin n) :
    (thermal n l).mass i = finiteWeight n l i.val := by
  simp only [thermal,finiteWeight,div_eq_mul_inv,mul_comm]

def sizes (n : ℕ) [NeZero n] {l : ℝ} (hl : 0 ≤ l) : Law (Fin n) :=
  inverse (thermal n l) (finiteWeight n l) (thermal_mass l) (weightCM hl)

theorem profile_sizes (n : ℕ) [NeZero n] {l : ℝ} (hl : 0 ≤ l) :
    profile (sizes n hl) = thermal n l :=
  profile_inverse _ _ _ _

theorem gap_continuous (f : ℝ → ℕ → ℝ) (hf : ∀ i, Continuous (fun l => f l i)) (k j : ℕ) :
    Continuous (fun l => gap (f l) k j) := by
  induction k generalizing j with
  | zero => exact hf j
  | succ k ih =>
    simp only [gap]
    exact (ih j).sub (ih (j+1))

theorem raw_continuous {n : ℕ} [NeZero n] (k : Fin n) :
    Continuous (fun l => raw n (finiteWeight n l) k) := by
  have h (i) : Continuous (fun l => finiteWeight n l i) :=
    ((part_continuous n).inv₀ (fun l => (part_pos (npos n) l).ne')).mul
      (continuous_id.neg.mul continuous_const).rexp
  exact continuous_const.mul (gap_continuous _ h _ _)

end HarmonicMenu
