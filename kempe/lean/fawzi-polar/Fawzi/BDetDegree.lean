import Fawzi.BWPrefix
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! # A polynomial count for the sum of Pascal minors
An ordered tuple of k distinct rows is split at its largest element. For
each permutation in the determinant expansion the resulting k nested
prefix sums raise the degree by at most k. -/

noncomputable section
namespace Fawzi.B
open Finset Polynomial

def chooseDetSum (r m : ℕ) : ℝ :=
  ∑ s : ↥((Finset.range m).powersetCard r),
    (Matrix.of fun i j : Fin r =>
      ((s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2 i).choose j.val : ℝ)).det

/-- The extra branch is never used on the summation domain. -/
def chooseTupleEntry {k : ℕ} (s : Finset ℕ) (i : Fin k) : ℕ :=
  if h : s.card = k then s.orderEmbOfFin h i else 0

def chooseTuple {k : ℕ} (f : Fin k → ℕ) (m : ℕ) : ℝ :=
  ∑ s ∈ (range m).powersetCard k, ∏ i, ((chooseTupleEntry s i).choose (f i) : ℝ)

theorem chooseTuple_insert {m k : ℕ} {s : Finset ℕ} (hs : s ∈ (range m).powersetCard k)
    (f : Fin (k + 1) → ℕ) :
    (∏ i, ((chooseTupleEntry (insert m s) i).choose (f i) : ℝ)) =
    (∏ i : Fin k, ((chooseTupleEntry s i).choose (f i.castSucc) : ℝ)) *
      (m.choose (f (Fin.last k)) : ℝ) := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
  have hnot : m ∉ s := fun h => notMem_range_self (hsub h)
  have hcard' : (insert m s).card = k + 1 := by rw [card_insert_of_notMem hnot, hcard]
  let e := (insert m s).orderEmbOfFin hcard'
  have he : e (Fin.last k) = m := by
    have hh : e (Fin.last k) = (insert m s).max' (by simp) :=
      orderEmbOfFin_last hcard' (Nat.succ_pos k)
    rw [hh]
    refine le_antisymm (max'_le _ _ _ ?_) (le_max' _ _ (mem_insert_self _ _))
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    · exact (mem_range.mp (hsub hi)).le
  have hcast : (fun i : Fin k => e i.castSucc) = s.orderEmbOfFin hcard := by
    refine orderEmbOfFin_unique hcard ?_ (e.strictMono.comp Fin.strictMono_castSucc)
    intro i
    have hlt := e.strictMono i.castSucc_lt_last
    rw [he] at hlt
    exact (mem_insert.mp (orderEmbOfFin_mem _ hcard' i.castSucc)).resolve_left hlt.ne
  rw [Fin.prod_univ_castSucc]
  simp only [chooseTupleEntry, dite_eq_left hcard', dite_eq_left hcard]
  change (∏ i : Fin k, ((e i.castSucc).choose (f i.castSucc) : ℝ)) *
    ((e (Fin.last k)).choose (f (Fin.last k)) : ℝ) = _
  rw [he]
  congr 1
  exact prod_congr rfl fun i _ => by rw [show e i.castSucc = _ from congrFun hcast i]

theorem chooseTuple_succ {k : ℕ} (f : Fin (k+1) → ℕ) (m : ℕ) :
    chooseTuple f (m + 1) = chooseTuple f m +
      chooseTuple (fun i : Fin k => f i.castSucc) m * (m.choose (f (Fin.last k)) : ℝ) := by
  have hd : Disjoint ((range m).powersetCard (k + 1))
      (((range m).powersetCard k).image (insert m)) := by
    refine disjoint_left.mpr ?_
    intro s hs hi
    obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    exact notMem_range_self ((mem_powersetCard.mp hs).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (fun s : Finset ℕ => insert m s) ↑((range m).powersetCard k) := by
    intro s hs t ht he
    have hs' : m ∉ s := fun h => notMem_range_self ((mem_powersetCard.mp hs).1 h)
    have ht' : m ∉ t := fun h => notMem_range_self ((mem_powersetCard.mp ht).1 h)
    simpa only [erase_insert hs', erase_insert ht'] using congrArg (fun x : Finset ℕ => x.erase m) he
  unfold chooseTuple
  rw [range_add_one, powersetCard_succ_insert notMem_range_self, sum_union hd, sum_image hinj,
    Finset.sum_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun _ hs => chooseTuple_insert hs f)

theorem chooseTuple_prefix {k : ℕ} (f : Fin (k+1) → ℕ) (m : ℕ) :
    chooseTuple f m = ∑ t ∈ range m,
      chooseTuple (fun i : Fin k => f i.castSucc) t * (t.choose (f (Fin.last k)) : ℝ) := by
  induction m with
  | zero =>
    rw [chooseTuple, powersetCard_eq_empty.mpr (by simp : (range 0).card < k + 1)]
    simp
  | succ m ih => rw [chooseTuple_succ, ih, Finset.sum_range_succ]

theorem chooseTuple_degree {k : ℕ} (f : Fin k → ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ k + ∑ i, f i ∧
      ∀ m : ℕ, P.eval (m : ℝ) = chooseTuple f m := by
  induction k with
  | zero =>
    refine ⟨1, by simp, fun m => ?_⟩
    simp [chooseTuple]
  | succ k ih =>
    obtain ⟨P, hP, he⟩ := ih (fun i => f i.castSucc)
    let d := f (Fin.last k)
    let Q := descPochhammer ℝ d * C (d.factorial : ℝ)⁻¹
    have hQ : Q.natDegree ≤ d := by
      refine natDegree_mul_le.trans ?_
      rw [descPochhammer_natDegree, natDegree_C, add_zero]
    refine ⟨wedgePrefix (P * Q), ?_, fun m => ?_⟩
    · rw [Fin.sum_univ_castSucc]
      exact (wedgePrefix_degree _).trans ((Nat.add_le_add_right
        (natDegree_mul_le.trans (Nat.add_le_add hP hQ)) 1).trans_eq (by unfold d; ring))
    · rw [wedgePrefix_eval, chooseTuple_prefix]
      refine sum_congr rfl ?_
      intro i _
      rw [eval_mul, he, Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv]
      simp only [Q, d, eval_mul, eval_C]

theorem chooseDetSum_plain (r m : ℕ) :
    chooseDetSum r m = ∑ s ∈ (range m).powersetCard r,
      (Matrix.of fun i j : Fin r => ((chooseTupleEntry s i).choose j.val : ℝ)).det := by
  rw [chooseDetSum, Finset.sum_subtype ((range m).powersetCard r) (p := fun s => s ∈ (range m).powersetCard r) (fun _ => Iff.rfl)]
  refine sum_congr rfl ?_
  intro s _
  simp only [chooseTupleEntry, dite_eq_left (mem_powersetCard.mp s.property).2]

theorem chooseDetSum_self (r : ℕ) : chooseDetSum r r = 1 := by
  have hs : (range r).powersetCard r = {range r} := by simpa using powersetCard_self (range r)
  have hf : (fun i : Fin r => i.val) = (range r).orderEmbOfFin (card_range r) :=
    orderEmbOfFin_unique _ (fun i => mem_range.mpr i.isLt) Fin.val_strictMono
  rw [chooseDetSum_plain, hs, sum_singleton]
  simp only [chooseTupleEntry, dite_eq_left (card_range r), ← hf]
  rw [Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    rw [Matrix.of_apply]
    exact_mod_cast Nat.choose_eq_zero_of_lt (show i.val < j.val from hij)

theorem chooseDetSum_expand (r m : ℕ) :
    chooseDetSum r m = ∑ σ : Equiv.Perm (Fin r),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * chooseTuple (fun i => (σ i).val) m := by
  rw [chooseDetSum_plain]
  simp only [chooseTuple, mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl ?_
  intro s _
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [Matrix.transpose_apply, Matrix.of_apply]

theorem chooseDetSum_degree (r : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ r*(r+1)/2 ∧
      ∀ m : ℕ, P.eval (m : ℝ) = chooseDetSum r m := by
  choose Q hQ he using fun σ : Equiv.Perm (Fin r) =>
    chooseTuple_degree (fun i => (σ i).val)
  refine ⟨∑ σ : Equiv.Perm (Fin r), C ((Equiv.Perm.sign σ : ℤ) : ℝ) * Q σ, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro σ _
    refine (natDegree_C_mul_le _ _).trans ((hQ σ).trans ?_)
    rw [Equiv.sum_comp σ Fin.val, Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.succ_sub_one, show (r+1)*(r+1+1) = (r+1)*r + 2*(r+1) by ring]
      omega
  · intro m
    rw [eval_finsetSum, chooseDetSum_expand]
    simp only [eval_mul, eval_C, he]

end Fawzi.B
