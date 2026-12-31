/- SPDX-License-Identifier: Apache-2.0
   A first-live scalar response has total split rank at most hidden dimension.
   No invertibility, sign, or stochastic assumption. -/
import Profile

noncomputable section
namespace WordProbe
open scoped Classical
open Module Submodule
variable {V S : Type*} [AddCommGroup S] [Module ℚ S]
variable {B : Blending V} {T : List V → ℚ}

/-- Hidden state after each nonempty prefix. Each nonempty suffix acts as a linear readout. -/
structure Hidden (V S : Type*) [AddCommGroup S] [Module ℚ S] (T : List V → ℚ) where
  load : List V → S
  read : List V → S →ₗ[ℚ] ℚ
  split : ∀ u v : List V, 0 < u.length → 0 < v.length → T (u++v) = read v (load u)

/-- Prefix filtration including only nonempty words. -/
def Hidden.reach (A : Hidden V S T) (p : ℕ) : Submodule ℚ S :=
  span ℚ {x | ∃ u : List V, 0 < u.length ∧ u.length ≤ p ∧ A.load u = x}

/-- Test on all suffixes of length q; padded on the other words by zero. -/
def Hidden.test (A : Hidden V S T) (q : ℕ) : S →ₗ[ℚ] List V → ℚ where
  toFun x v := if v.length = q then A.read v x else 0
  map_add' x y := by ext v; simp; split <;> simp
  map_smul' r x := by ext v; simp

lemma Hidden.reach_le (A : Hidden V S T) {p r : ℕ} (e : p ≤ r) :
    A.reach p ≤ A.reach r := by
  apply Submodule.span_mono
  rintro x ⟨u,hu,lu,eq⟩
  exact ⟨u,hu,lu.trans e,eq⟩

lemma Hidden.rows_le (A : Hidden V S T) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    rows T p q ≤ LinearMap.range ((A.test q).domRestrict (A.reach p)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  change entry T p q u ∈ _
  by_cases e : u.length = p
  · have mem : A.load u ∈ A.reach p := Submodule.subset_span ⟨u,by omega,e.le,rfl⟩
    refine ⟨⟨_,mem⟩,?_⟩
    ext v
    by_cases f : v.length = q
    · simp only [LinearMap.domRestrict_apply,test,LinearMap.coe_mk,AddHom.coe_mk,entry,f,e,
        and_self,ite_true]
      exact (A.split u v (by omega) (by omega)).symm
    · simp [test,entry,f]
  · have z : entry T p q u = 0 := by ext v; simp [entry,e]
    rw [z]
    exact Submodule.zero_mem _

/-- The observable vanishes for shorter words that have an interior cut. -/
def Quiet (T : List V → ℚ) (n : ℕ) : Prop :=
  ∀ w, 2 ≤ w.length → w.length < n → T w = 0

lemma Hidden.early_kernel (A : Hidden V S T) {p q : ℕ} (hq : 0 < q)
    (quiet : Quiet T (p+1+q)) :
    A.reach p ≤ LinearMap.ker (A.test q) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,lu,rfl⟩
  change A.test q (A.load u) = 0
  ext v
  by_cases e : v.length = q
  · have z := quiet (u++v) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
    rw [A.split u v hu (by omega)] at z
    simpa [test,e] using z
  · simp [test,e]

variable [FiniteDimensional ℚ S]

lemma Hidden.rows_finite (A : Hidden V S T) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    FiniteDimensional ℚ (rows T p q) :=
  Submodule.finiteDimensional_of_le (A.rows_le hp hq)

/-- At a first-live length the cut rank is bounded by the increment in reachability. -/
theorem Hidden.increment (A : Hidden V S T) {p q : ℕ} (hq : 0 < q)
    (quiet : Quiet T (p+1+q)) :
    cutRank T (p+1) q + finrank ℚ (A.reach p) ≤ finrank ℚ (A.reach (p+1)) := by
  let f := (A.test q).domRestrict (A.reach (p+1))
  have sub := A.reach_le (Nat.le_succ p)
  have ker : LinearMap.range (Submodule.inclusion sub) ≤ LinearMap.ker f := by
    rintro _ ⟨x,rfl⟩
    exact A.early_kernel hq quiet x.property
  have bound := Submodule.finrank_mono ker
  rw [LinearMap.finrank_range_of_inj (Submodule.inclusion_injective sub)] at bound
  have eq := f.finrank_range_add_finrank_ker
  rw [← eq]
  exact Nat.add_le_add (Submodule.finrank_mono (A.rows_le (by omega) hq)) bound

/-- Telescope over all interior cuts of a first-live word of length n+1. -/
theorem Hidden.profile_bound (A : Hidden V S T) {n : ℕ} (quiet : Quiet T (n+1)) :
    (profile T n).sum ≤ finrank ℚ S := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ((List.range k).map fun i => cutRank T (i+1) (n-i)).sum ≤ finrank ℚ (A.reach k) := by
    induction k with
    | zero => simp
    | succ i ih =>
      rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
      have step := A.increment (p:=i) (q:=n-i) (by omega)
        (by rwa [show i+1+(n-i)=n+1 by omega])
      have := ih (by omega)
      omega
  exact (aux n le_rfl).trans (Submodule.finrank_le _)

/-- No more than floor((h+1)/3) switches are necessary to expose the first nonzero
    response. The word length is unchanged. -/
theorem Hidden.detect (A : Hidden V S T) {n : ℕ} {w : List V} (aff : Affine B T)
    (hw : w.length=n+1) (quiet : Quiet T (n+1)) (live : T w ≠ 0) :
    ∃ z : List V, z.length = w.length ∧ T z ≠ 0 ∧
      3 * switches z ≤ finrank ℚ S + 1 ∧
      switches z + z.length ≤ finrank ℚ S + 1 := by
  obtain ⟨z,len,nz,cost,short⟩ := detect_rank aff hw live
    (fun i hi => A.rows_finite (by omega) (by omega))
  have cmp : (clipped T n).sum ≤ (profile T n).sum := by
    have e := List.sum_le_sum (l:=profile T n) (f:=fun i => min 3 i) (g:=id)
      (fun i _ => min_le_right _ _)
    simpa [clipped] using e
  have := cmp.trans (A.profile_bound quiet)
  exact ⟨z,len,nz,by omega,by omega⟩

/-- It suffices to test the staircase of lengths and switch counts indicated below.
    A test with many switches never needs to attain the length-only cutoff h+1. -/
theorem Hidden.all_words (A : Hidden V S T) (aff : Affine B T) :
    (∀ w : List V, 2 ≤ w.length → 3 * switches w ≤ finrank ℚ S + 1 →
      switches w + w.length ≤ finrank ℚ S + 1 → T w = 0) ↔
    ∀ w : List V, 2 ≤ w.length → T w = 0 := by
  refine ⟨?_,fun h w hw _ _ => h w hw⟩
  intro checked w hw
  by_contra bad
  have existsLength : ∃ n, ∃ z : List V, z.length = n ∧ 2 ≤ n ∧ T z ≠ 0 :=
    ⟨_,w,rfl,hw,bad⟩
  let n := Nat.find existsLength
  obtain ⟨u,hu,nu,live⟩ := Nat.find_spec existsLength
  have hu' : u.length = n-1+1 := by dsimp [n]; omega
  have quiet : Quiet T (n-1+1) := by
    intro z hz short
    by_contra nz
    have e : n ≤ z.length := Nat.find_min' existsLength ⟨z,rfl,hz,nz⟩
    dsimp [n] at e short
    omega
  obtain ⟨z,len,nz,cost,short⟩ := A.detect aff hu' quiet live
  exact nz (checked z (by omega) cost short)

end WordProbe
