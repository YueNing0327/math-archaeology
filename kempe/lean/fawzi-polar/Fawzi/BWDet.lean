import Fawzi.BWedgeDefs
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Basic.Real.Basic

noncomputable section
namespace Fawzi.B
open Finset ExteriorAlgebra Polynomial

/-- Appending an index larger than the entire row keeps sorted order. -/
theorem sort_insert_upper {s : Finset ℕ} {m : ℕ} (h : s ⊆ range m) :
    (insert m s).sort = s.sort ++ [m] := by
  have hu (i : ℕ) (hi : i ∈ s.sort) : i < m :=
    mem_range.mp (h (mem_sort _ |>.mp hi))
  have hn : (s.sort ++ [m]).Nodup := by
    refine List.nodup_append.mpr ⟨s.sort_nodup _, by simp, ?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    exact (hu i hi).ne
  have hp : (s.sort ++ [m]).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨s.pairwise_sort _, by simp, ?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    exact (hu i hi).le
  have he : (s.sort ++ [m]).toFinset = insert m s := by
    ext x
    simp
  exact he ▸ (List.toFinset_sort (· ≤ ·) hn).mpr hp

/-- This formula works even for noncommutative rings, because we use sorted lists. -/
theorem wedgeSum_powersetCard {A : Type*} [Ring A] (v : ℕ → A) (m k : ℕ) :
    wedgeSum v m k = ∑ s ∈ (range m).powersetCard k, (s.sort.map v).prod := by
  induction m generalizing k with
  | zero => cases k with
    | zero => simp
    | succ k => rw [wedgeSum_zero_succ, powersetCard_eq_empty.mpr (by simp), sum_empty]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hnot : m ∉ range m := by simp
      have hdisj : Disjoint ((range m).powersetCard (k+1))
          (((range m).powersetCard k).image (insert m)) := by
        rw [disjoint_left]
        intro s hs hs'
        obtain ⟨t, _, rfl⟩ := mem_image.mp hs'
        exact hnot ((mem_powersetCard.mp hs).1 (mem_insert_self _ _))
      have hinj : Set.InjOn (fun s : Finset ℕ => insert m s) ((range m).powersetCard k : Set (Finset ℕ)) := by
        intro s hs t ht he
        have hs' : m ∉ s := fun h => hnot ((mem_powersetCard.mp hs).1 h)
        have ht' : m ∉ t := fun h => hnot ((mem_powersetCard.mp ht).1 h)
        simpa only [erase_insert hs', erase_insert ht'] using
          congrArg (fun S : Finset ℕ => S.erase m) he
      rw [wedgeSum_succ_succ, ih, ih, range_add_one, powersetCard_succ_insert hnot,
        sum_union hdisj, sum_image hinj, sum_mul]
      congr 1
      refine sum_congr rfl fun s hs => ?_
      rw [sort_insert_upper (mem_powersetCard.mp hs).1]
      simp

abbrev ChooseExterior (r : ℕ) := ExteriorAlgebra ℝ (Fin r → ℝ)

def chooseVector (r n : ℕ) : ChooseExterior r :=
  ι ℝ (fun j : Fin r => (n.choose j.val : ℝ))

theorem chooseVector_anticomm (r i j : ℕ) :
    chooseVector r i * chooseVector r j = -(chooseVector r j * chooseVector r i) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap _ _)

theorem chooseVector_sq_zero (r i : ℕ) : chooseVector r i * chooseVector r i = 0 :=
  ι_sq_zero _

private def binomPoly (k : ℕ) : ℝ[X] :=
  descPochhammer ℝ k * C (k.factorial : ℝ)⁻¹

private theorem binomPoly_eval (k n : ℕ) : (binomPoly k).eval (n:ℝ) = (n.choose k : ℝ) := by
  rw [binomPoly, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv]

def chooseVectorPoly (r : ℕ) : Polynomial (ChooseExterior r) :=
  ∑ j : Fin r, C (ι ℝ (Pi.single j (1 : ℝ))) *
    (binomPoly j.val).map (algebraMap ℝ (ChooseExterior r))

theorem chooseVectorPoly_eval (r n : ℕ) :
    (chooseVectorPoly r).eval (n:ChooseExterior r) = chooseVector r n := by
  have he (j : Fin r) :
      ((binomPoly j.val).map (algebraMap ℝ (ChooseExterior r))).eval (n:ChooseExterior r) =
        algebraMap ℝ (ChooseExterior r) (n.choose j.val : ℝ) := by
    simpa only [map_natCast, binomPoly_eval] using
      (eval_map_apply (p := binomPoly j.val) (algebraMap ℝ (ChooseExterior r)) (n:ℝ))
  simp only [chooseVectorPoly, eval_finsetSum, eval_C_mul, he, ← Algebra.commutes,
    ← Algebra.smul_def, ← map_smul, ← map_sum, chooseVector]
  congr 1
  funext i
  simp [Pi.single_apply]

/-- Extend the row determinant to a linear functional on the full exterior algebra. -/
def chooseTop (r : ℕ) : ChooseExterior r →ₗ[ℝ] ℝ :=
  liftAlternating fun k =>
    if h : r = k then h ▸ (Matrix.detRowAlternating (R := ℝ) (n := Fin r)) else 0

theorem chooseTop_apply (r : ℕ) (v : Fin r → Fin r → ℝ) :
    chooseTop r (ιMulti ℝ r v) = (Matrix.of v).det := by
  rw [chooseTop, liftAlternating_apply_ιMulti, dite_eq_left rfl]
  rfl

theorem chooseTop_wedgeSum (r m : ℕ) :
    chooseTop r (wedgeSum (chooseVector r) m r) =
      ∑ s : ↥((Finset.range m).powersetCard r), (Matrix.of fun i j : Fin r =>
        ((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 i).choose j.val : ℝ)).det := by
  rw [wedgeSum_powersetCard, ← sum_attach, map_sum]
  refine sum_congr rfl fun s _ => ?_
  let y := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
  have hlist : (s.val.sort.map (chooseVector r)).prod =
      ιMulti ℝ r (fun i j : Fin r => ((y i).choose j.val : ℝ)) := by
    rw [ιMulti_apply, List.ofFn_eq_map, ← s.val.listMap_orderEmbOfFin_finRange
      (Finset.mem_powersetCard.mp s.property).2, List.map_map]
    rfl
  rw [hlist, chooseTop_apply]

end Fawzi.B
