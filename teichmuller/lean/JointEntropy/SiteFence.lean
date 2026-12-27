import JointEntropy.SiteLocalDefs
import JointEntropy.MergeFence

/-! Rank-chain §4, actual collections for a grid row. A positive left
endpoint contributes twice its increment over the zero-height price:
once in the fence and once because the signed difference subtracts it.
The rightmost such edge also bounds every hole with occupation to its
right (left-turn §2). -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Site

variable {m : ℕ} {w : ℝ → ℝ}

/-- Index each positive left endpoint by the empty cell just before it. -/
def leftEdges (A : Set (Fin m)) : Set (Fin m) :=
  {j | j ∉ A ∧ ∃ k ∈ A, j.val + 1 = k.val}

private def occ (A : Set (Fin m)) (j : Fin m) : ℝ :=
  A.indicator (fun _ => 1) j

private def after (A : Set (Fin m)) (j : Fin m) : ℝ :=
  if h : j.val + 1 < m then occ A ⟨j.val+1,h⟩ else 0

private theorem sum_on (A : Set (Fin m)) (f : Fin m → ℝ) :
    (∑ j, A.indicator f j) = ∑ j ∈ A.toFinset, f j := by
  simpa using Finset.sum_indicator_subset f (Finset.subset_univ A.toFinset)

private theorem shift [NeZero m] (A : Set (Fin m)) (w : ℝ → ℝ) :
    (∑ j, w ((j.val:ℝ)/m) * occ A j) =
      w 0 * occ A 0 + ∑ j, w (edgeTop j) * after A j := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => w (edgeTop j) * after A j)]
    have hlast : after A (Fin.last n) = 0 := by simp [after]
    rw [hlast, mul_zero, add_zero, Fin.val_zero, Nat.cast_zero, zero_div]
    refine congrArg (w 0 * occ A 0 + ·) (Finset.sum_congr rfl fun j _ => ?_)
    have hj : j.castSucc.val + 1 < n+1 := Nat.succ_lt_succ j.isLt
    rw [after, dite_eq_left hj, edgeTop, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rfl

private theorem jump_price (A : Set (Fin m)) (w : ℝ → ℝ) (j : Fin m) :
    w (edgeTop j) * jump A j =
      (w (edgeTop j) * occ A j - w (edgeTop j) * after A j) +
        2 * (leftEdges A).indicator (fun k => w (edgeTop k)) j := by
  change w (edgeTop j) * |occ A j - after A j| = _
  by_cases hj : j.val + 1 < m
  · let k : Fin m := ⟨j.val+1,hj⟩
    have he : j ∈ leftEdges A ↔ j ∉ A ∧ k ∈ A := by
      exact ⟨fun h => ⟨h.1, by
        obtain ⟨i,hi,hi'⟩ := h.2
        exact (show i = k from Fin.ext hi'.symm) ▸ hi⟩,
        fun h => ⟨h.1,k,h.2,rfl⟩⟩
    have hn : after A j = occ A k := by rw [after, dite_eq_left hj]
    rw [hn]
    by_cases ha : j ∈ A <;> by_cases hb : k ∈ A <;>
      simp [occ, ha, hb, he]
    ring
  · have he : j ∉ leftEdges A := by
      rintro ⟨_,k,_,h⟩
      exact hj (h.trans_lt k.isLt)
    rw [after, dite_eq_right hj, indicator_of_notMem he]
    by_cases ha : j ∈ A <;> simp [occ, ha]

private theorem join_top [NeZero m] (A : Set (Fin m)) (w : ℝ → ℝ) :
    join A w 1 = w 0 + ∑ j,
      (w (edgeTop j) * occ A j - w ((j.val:ℝ)/m) * occ A j) := by
  rw [join, ← sum_on]
  refine congrArg (w 0 + ·) (Finset.sum_congr rfl fun j _ => ?_)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have htop : edgeTop j ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast j.isLt)
  have hbot : (j.val:ℝ)/m ≤ 1 := (div_le_one hm).mpr (Nat.cast_le.mpr j.isLt.le)
  rw [indicator_apply, min_eq_left htop, min_eq_left hbot]
  by_cases hj : j ∈ A <;> simp [occ, hj]

private theorem split_price [NeZero m] (A : Set (Fin m)) (w : ℝ → ℝ) :
    fence A w = join A w 1 - w 0 + w 0 * occ A 0 +
      2 * ∑ j ∈ (leftEdges A).toFinset, w (edgeTop j) := by
  rw [join_top, fence]
  simp_rw [jump_price, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_on, shift A w]
  ring

/-- Exact rank-chain §4 identity. The constant-price fence counts all
positive endpoints, including every inner wall. -/
theorem fence_join_exact [NeZero m] (A : Set (Fin m)) (w : ℝ → ℝ) :
    fence A w = join A w 1 - w 0 + w 0 * fence A (fun _ => 1) +
      2 * ∑ j ∈ (leftEdges A).toFinset, (w (edgeTop j)-w 0) := by
  rw [split_price, split_price, Finset.sum_sub_distrib]
  simp only [show join A (fun _ => 1) 1 = 1 by simp [join], Finset.sum_const, nsmul_eq_mul]
  ring

private theorem increment_nn (hw : MonotoneOn w (Ici 0)) (j : Fin m) :
    0 ≤ w (edgeTop j) - w 0 := by
  have ht : 0 ≤ edgeTop j := by unfold edgeTop; positivity
  exact sub_nonneg.mpr (hw (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht)

private theorem strip_pos [NeZero m] {A : Set (Fin m)} (h : A.Nonempty) :
    0 < volume.real (strip A) := by
  rw [strip_volume, frac]
  exact div_pos (Nat.cast_pos.mpr ((ncard_pos (s := A)).mpr h)) (Nat.cast_pos.mpr (NeZero.pos m))

private theorem bad_nonempty {A : Set (Fin m)} (h : 0 < height 0.173 (strip A)) :
    A.Nonempty := by
  by_contra he
  have hu := (height_at_bounds (d := 0.173) (by norm_num) (strip A)).2
  have hz := h.trans_le hu
  simp [not_nonempty_iff_eq_empty.mp he, strip] at hz

/-- The full left-edge increment can be spent in addition to both
the virtual row and the bad-line zero-height charge. -/
theorem fence_join_extra [NeZero m] (hz : 0 ≤ w 0)
    (A : Set (Fin m)) :
    (if 0 < volume.real (strip A) then join A w 1 else 0) +
    (if 0 < height 0.173 (strip A) then w 0 else 0) +
      2 * ∑ j ∈ (leftEdges A).toFinset, (w (edgeTop j)-w 0) ≤ fence A w := by
  rw [fence_join_exact]
  refine add_le_add_left ?_ _
  have hc := mul_le_mul_of_nonneg_left (fence_count A) hz
  by_cases hl : 0 < volume.real (strip A)
  · rw [ite_eq_left hl] at hc ⊢
    by_cases hb : 0 < height 0.173 (strip A)
    · rw [ite_eq_left hb] at hc ⊢
      linarith only [hc]
    · rw [ite_eq_right hb] at hc ⊢
      linarith only [hc]
  · have he : A = ∅ := not_nonempty_iff_eq_empty.mp fun h => hl (strip_pos h)
    have hb : ¬0 < height 0.173 (strip A) := fun h => hl (strip_pos (bad_nonempty h))
    rw [ite_eq_right hl, ite_eq_right hb] at hc ⊢
    rw [show join A w 1 = w 0 by simp [join, he]]
    linarith only [hc]

theorem fence_join {m : ℕ} [NeZero m] {w : ℝ → ℝ} (hw : MonotoneOn w (Ici 0))
    (hz : 0 ≤ w 0) (A : Set (Fin m)) :
    (if 0 < volume.real (strip A) then join A w 1 else 0) +
    (if 0 < height 0.173 (strip A) then w 0 else 0) ≤ fence A w := by
  refine le_trans (le_add_of_nonneg_right ?_) (fence_join_extra hz A)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => increment_nn hw j)

private theorem bad_left [NeZero m] {A : Set (Fin m)} (h : 0 < height 0.173 (strip A)) :
    (leftEdges A).toFinset.Nonempty := by
  by_contra he
  have hc := fence_count A
  rw [ite_eq_left (strip_pos (bad_nonempty h)), ite_eq_left h, split_price,
      Finset.not_nonempty_iff_eq_empty.mp he] at hc
  by_cases ha : (0:Fin m) ∈ A <;> norm_num [join, occ, ha] at hc

private theorem hole_before_left {A : Set (Fin m)} {i k : Fin m}
    (hi : i ∉ A) (hk : k ∈ A) (hik : i < k) :
    ∃ j ∈ leftEdges A, i ≤ j := by
  let T := (Iic k \ A).toFinset
  have hiT : i ∈ T := Set.mem_toFinset.mpr ⟨hik.le,hi⟩
  let j := T.max' ⟨i,hiT⟩
  have hj : j ∈ Iic k \ A := Set.mem_toFinset.mp (T.max'_mem ⟨i,hiT⟩)
  have hjk : j < k := lt_of_le_of_ne hj.1 (fun he => hj.2 (he.symm ▸ hk))
  let l : Fin m := ⟨j.val+1, lt_of_le_of_lt (Fin.lt_def.mp hjk) k.isLt⟩
  have hl : l ∈ A := by
    by_contra he
    have hlT : l ∈ T := Set.mem_toFinset.mpr ⟨Fin.lt_def.mp hjk,he⟩
    exact (Nat.not_succ_le_self j.val) (T.le_max' l hlT)
  exact ⟨j, ⟨hj.2,l,hl,rfl⟩, T.le_max' i hiT⟩

/-- The rightmost positive left endpoint is chosen before the price w.
Every empty cell that still sees occupied cells to the right is no
farther right than j. Its upper boundary therefore lies at or below
the retained endpoint. -/
theorem fence_join_left [NeZero m] {A : Set (Fin m)} (h : 0 < height 0.173 (strip A)) :
    ∃ j ∈ leftEdges A, 0 < edgeTop j ∧
      (∀ i k, i ∉ A → k ∈ A → i < k → i ≤ j) ∧
      ∀ w : ℝ → ℝ, MonotoneOn w (Ici 0) → 0 ≤ w 0 →
        join A w 1 + (2*w (edgeTop j) - w 0) ≤ fence A w := by
  let T := (leftEdges A).toFinset
  let j := T.max' (bad_left h)
  have hj : j ∈ T := T.max'_mem (bad_left h)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨j, Set.mem_toFinset.mp hj, by unfold edgeTop; positivity, ?_, ?_⟩
  · intro i k hi hk hik
    obtain ⟨l,hl,hil⟩ := hole_before_left hi hk hik
    exact hil.trans (T.le_max' l (Set.mem_toFinset.mpr hl))
  · intro w hw hz
    have he := fence_join_extra hz A
    rw [ite_eq_left (strip_pos (bad_nonempty h)), ite_eq_left h] at he
    have ht := Finset.single_le_sum (f := fun k => w (edgeTop k) - w 0)
      (fun k _ => increment_nn hw k) hj
    unfold T at ht
    linarith only [ht, he]

end JointEntropy.Grid.Site
