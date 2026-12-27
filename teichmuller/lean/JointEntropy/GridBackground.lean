import JointEntropy.GridMixDefs
import JointEntropy.GridStrip
import JointEntropy.GridResample

/-! On a lower grid set, the background seen by the next coordinate
is antitone: previous replacements use the ORIGINAL line lengths. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid

variable {d m : ℕ} {E : Set (Cell d m)} {u : Pt d}

theorem point_mem (x : Cell d m) (hu : u ∈ Icc 0 1) : point x u ∈ Icc 0 1 := by
  have h (j : Fin d) : point x u j ∈ Icc (0:ℝ) 1 := by
    have hm : ((x j).val : ℝ)+1 ≤ m := by exact_mod_cast (x j).isLt
    have hm0 : 0 < (m:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (x j).val]
    have hj : u j ≤ 1 := hu.2 j
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) (hu.1 j)) hm0.le,
      (div_le_one hm0).mpr (by linarith only [hm,hj])⟩
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem mixed_mem (E : Set (Cell d m)) (J : Finset (Fin d)) (x : Cell d m)
    (hu : u ∈ Icc 0 1) : mixedPt E J x u ∈ Icc 0 1 := by
  have h (j : Fin d) : mixedPt E J x u j ∈ Icc (0:ℝ) 1 := by
    unfold mixedPt
    split
    · exact ⟨mul_nonneg (hu.1 j) (frac_mem _).1,
        (mul_le_of_le_one_left (frac_mem _).1 (hu.2 j)).trans (frac_mem _).2⟩
    exact ⟨(point_mem x hu).1 j,(point_mem x hu).2 j⟩
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

theorem mixed_continuous (E : Set (Cell d m)) (J : Finset (Fin d)) (x : Cell d m) :
    Continuous (mixedPt E J x) := by
  apply continuous_pi
  intro i
  unfold mixedPt
  by_cases hi : i ∈ J <;> simp only [hi, ite_true, ite_false, point] <;> fun_prop

def background (E : Set (Cell d m)) (J : Finset (Fin d)) (x : Cell d m)
    (u : Pt d) (k : Fin d) (i : Fin m) : Pt d :=
  update (sample E J x u k i) k 0

theorem background_mem (E : Set (Cell d m)) (J : Finset (Fin d))
    (x : Cell d m) (hu : u ∈ Icc 0 1) (k : Fin d) (i : Fin m) :
    background E J x u k i ∈ Icc 0 1 := by
  have h := mixed_mem E J (update x k i) hu
  constructor <;> intro j <;> by_cases he : j = k
  · simp [background,he]
  · rw [background, update_of_ne he]; exact h.1 j
  · simp [background,he]
  · rw [background, update_of_ne he]; exact h.2 j

theorem background_anti (hE : IsLowerSet E) (J : Finset (Fin d))
    (x : Cell d m) (hu : u ∈ Icc 0 1) (k : Fin d) :
    Antitone (background E J x u k) := by
  intro i j hij z
  by_cases h : z = k
  · simp [background,h]
  rw [background, background, update_of_ne h, update_of_ne h]
  unfold sample mixedPt
  by_cases hz : z ∈ J
  · simp only [hz, ite_true]
    have hs : line E z (update x k j) ⊆ line E z (update x k i) := by
      intro l hl
      refine hE (b := update (update x k i) z l) (a := update (update x k j) z l) ?_ hl
      intro w
      by_cases hw : w = z
      · simp [hw]
      rw [update_of_ne hw, update_of_ne hw]
      by_cases he : w = k
      · simpa [he] using hij
      simp [update_of_ne he]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hs)) (Nat.cast_nonneg _)) (hu.1 z)
  simp [hz, point, update_of_ne h]

theorem mixed_update (E : Set (Cell d m)) {J : Finset (Fin d)} (x : Cell d m)
    (u : Pt d) {k : Fin d} (hk : k ∉ J) (i : Fin m) (t : ℝ) :
    mixedPt E J (update x k i) (update u k t) =
        update (background E J x u k i) k (((i.val:ℝ)+t)/m) ∧
    mixedPt E (insert k J) (update x k i) (update u k t) =
        update (background E J x u k i) k (t * frac (line E k x)) := by
  have he : line E k (update x k i) = line E k x := by ext; simp [line]
  constructor <;> ext z <;> by_cases hz : z = k
  · simp [mixedPt, point, hz, hk]
  · simp [mixedPt, background, sample, point, update_of_ne hz]
  · simp [mixedPt, hz, he]
  · simp [mixedPt, background, sample, point, hz]

end JointEntropy.Grid

