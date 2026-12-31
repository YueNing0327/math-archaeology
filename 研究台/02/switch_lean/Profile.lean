/- SPDX-License-Identifier: Apache-2.0
   Actual row ranks of ordered matricizations, including infinite input sets. -/
import Switch
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section
namespace WordProbe
open scoped Classical
open Module Submodule
variable {V : Type*} {B : Blending V} {T : List V → ℚ}

def entry (T : List V → ℚ) (p q : ℕ) (u v : List V) : ℚ :=
  if u.length = p ∧ v.length = q then T (u ++ v) else 0

/-- Row span of the ordered split matrix. All other lengths are padded by zero. -/
def rows (T : List V → ℚ) (p q : ℕ) : Submodule ℚ (List V → ℚ) :=
  span ℚ (Set.range (entry T p q))

def cutRank (T : List V → ℚ) (p q : ℕ) : ℕ := finrank ℚ (rows T p q)

/-- Entrywise rank certificate from a basis of the row space. -/
lemma factor (T : List V → ℚ) (p q : ℕ) [FiniteDimensional ℚ (rows T p q)] :
    AtMost T p q (cutRank T p q) := by
  let c (u : List V) : rows T p q := ⟨entry T p q u, subset_span ⟨u,rfl⟩⟩
  let b := Module.finBasis ℚ (rows T p q)
  refine ⟨fun i u => (b.repr (c u)) i,fun i v => (b i).val v,?_⟩
  intro u v hu hv
  have ev := congrArg (fun w : rows T p q => w.val v) (b.sum_repr (c u))
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul] at ev
  have e : (c u).val v = T (u++v) := by simp [c,entry,hu,hv]
  rw [e] at ev
  exact ev.symm

lemma AtMost.pos {p q k : ℕ} {w : List V} (cap : AtMost T p q k)
    (hw : w.length = p+q) (live : T w ≠ 0) : 0 < k := by
  by_contra h
  have hk : k = 0 := by omega
  subst k
  obtain ⟨f,g,h⟩ := cap
  have eq := h (w.take p) (w.drop p) (by rw [List.length_take]; omega)
    (by rw [List.length_drop]; omega)
  exact live (by simpa using eq)

/-- The rank profile of a word of length n+1; n interior cuts. -/
def profile (T : List V → ℚ) (n : ℕ) : List ℕ :=
  (List.range n).map fun i => cutRank T (i+1) (n-i)

/-- Dimensions above three can be truncated before adding. -/
def clipped (T : List V → ℚ) (n : ℕ) : List ℕ :=
  (profile T n).map fun i => min 3 i

lemma costs {w : List V} {n : ℕ} (hw : w.length = n+1) (live : T w ≠ 0)
    (finite : ∀ i, i < n → FiniteDimensional ℚ (rows T (i+1) (n-i))) :
    Budget T (clipped T n) := by
  intro a k b eq
  have len : (clipped T n).length = n := by simp [clipped,profile]
  have ha : a.length < n := by
    rw [eq,List.length_append,List.length_cons] at len
    omega
  have prev : (clipped T n)[a.length]'(by omega) = k := by
    have aux (c : List ℕ) (e : c = a ++ k::b) (idx : a.length < c.length) : c[a.length] = k := by
      subst c
      simp
    exact aux _ eq _
  have key : min 3 (cutRank T (a.length+1) (n-a.length)) = k := by
    simpa only [clipped,profile,List.getElem_map,List.getElem_range] using prev
  have := finite _ ha
  have cap := factor T (a.length+1) (n-a.length)
  have pos := cap.pos (w:=w) (by omega) live
  refine ⟨by omega, ?_⟩
  intro small
  have e : cutRank T (a.length+1) (n-a.length) = k := by omega
  have e' : n-a.length=b.length+1 := by rw [eq,List.length_append,List.length_cons] at len; omega
  rw [e,e'] at cap
  exact cap

theorem detect_rank {n : ℕ} {w : List V} (aff : Affine B T) (hw : w.length=n+1)
    (live : T w ≠ 0) (finite : ∀ i, i < n → FiniteDimensional ℚ (rows T (i+1) (n-i))) :
    ∃ z : List V, z.length = w.length ∧ T z ≠ 0 ∧
      3 * switches z ≤ (clipped T n).sum + 1 ∧
      switches z + n ≤ (clipped T n).sum := by
  have len : (clipped T n).length = n := by simp [clipped,profile]
  simpa only [len] using detect aff (costs hw live finite) (by omega) live

end WordProbe
