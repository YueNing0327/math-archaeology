/- SPDX-License-Identifier: Apache-2.0
    A cut factorization gives an actual linear recurrence of at most that dimension.
    No positivity of a realizing matrix is asserted here. -/
import Extremal

noncomputable section
open scoped Classical
namespace WordProbe
open Module Submodule

variable {V S : Type*} [AddCommGroup S] [Module ℚ S]
variable {B : Blending V} {T : List V → ℚ}

/-- The profile of every possible *nonempty* continuation. -/
def residual (T : List V → ℚ) (u v : List V) : ℚ :=
  if v = [] then 0 else T (u ++ v)

def hull (T : List V → ℚ) : Submodule ℚ (List V → ℚ) :=
  span ℚ {x | ∃ u : List V, u ≠ [] ∧ residual T u = x}

def state (T : List V → ℚ) (u : List V) (hu : u ≠ []) : hull T :=
  ⟨residual T u,subset_span ⟨u,hu,rfl⟩⟩

def Hidden.report (A : Hidden V S T) : S →ₗ[ℚ] (List V → ℚ) where
  toFun x v := if v = [] then 0 else A.read v x
  map_add' x y := by ext v; simp; split <;> simp
  map_smul' c x := by ext v; simp

lemma Hidden.hull_le (A : Hidden V S T) : hull T ≤ LinearMap.range A.report := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨A.load u,?_⟩
  ext v
  by_cases hv : v = []
  · simp [report,residual,hv]
  · simp [report,residual,hv,A.split _ _ (List.length_pos_iff.mpr hu) (List.length_pos_iff.mpr hv)]

lemma Hidden.hull_cost [FiniteDimensional ℚ S] (A : Hidden V S T) :
    FiniteDimensional ℚ (hull T) ∧ finrank ℚ (hull T) ≤ finrank ℚ S := by
  refine ⟨finiteDimensional_of_le A.hull_le,(Submodule.finrank_mono A.hull_le).trans ?_⟩
  exact Nat.le.intro A.report.finrank_range_add_finrank_ker

/-- Shift along one input and forget the empty suffix. -/
def shift (x : V) : (List V → ℚ) →ₗ[ℚ] (List V → ℚ) where
  toFun s v := if v = [] then 0 else s (x::v)
  map_add' a b := by ext v; simp; split <;> simp
  map_smul' c a := by ext v; simp

lemma shift_residual (x : V) (u : List V) :
    shift x (residual T u) = residual T (u++[x]) := by
  ext v
  by_cases hv : v = [] <;> simp [shift,residual,hv]

lemma shift_stable (T : List V → ℚ) (x : V) :
    hull T ≤ (hull T).comap (shift x) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,_,rfl⟩
  change shift x (residual T u) ∈ hull T
  rw [shift_residual]
  exact (state T _ (by simp)).property

/-- The same transition is used at every site carrying x. -/
def update (T : List V → ℚ) (x : V) : Module.End ℚ (hull T) :=
  (shift x).restrict (show ∀ s ∈ hull T, shift x s ∈ hull T from fun _ hs => shift_stable T x hs)

def beginAt (T : List V → ℚ) (x : V) : hull T := state T [x] (by simp)

def endAt (T : List V → ℚ) (x : V) : hull T →ₗ[ℚ] ℚ where
  toFun s := s.val [x]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma running (T : List V → ℚ) (u : List V) (hu : u ≠ []) (v : List V) :
    v.foldl (fun a x => update T x a) (state T u hu) = state T (u++v) (by simp [hu]) := by
  induction v generalizing u with
  | nil => simp
  | cons x v ih =>
    have next : update T x (state T u hu) = state T (u++[x]) (by simp) :=
      Subtype.ext (shift_residual x u)
    rw [List.foldl_cons,next,ih]
    simp

/-- Explicit evaluation by a single family of linear maps. -/
theorem realize (T : List V → ℚ) (x y : V) (u : List V) :
    endAt T y (u.foldl (fun a z => update T z a) (beginAt T x)) = T (x::(u++[y])) := by
  unfold beginAt
  rw [running]
  simp [endAt,state,residual]

lemma hull_affine (h : Affine B T) (s : hull T) (u v : List V) (x y : V) (t : ℚ)
    (ht : t ∈ Set.Icc 0 1) :
    s.val (u++B.mix t x y::v) =
      (1-t)*s.val (u++x::v)+t*s.val (u++y::v) := by
  obtain ⟨s,hs⟩ := s
  change s (u ++ B.mix t x y :: v) = (1-t)*s (u++x::v) + t*s (u++y::v)
  induction hs using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨r,_,rfl⟩ := ha
    simpa [residual] using h (r++u) v x y t ht
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Pi.add_apply,ha,hb]
    ring
  | smul c a _ ha =>
    simp only [Pi.smul_apply,smul_eq_mul,ha]
    ring

/-- These maps depend affinely on the input. For Bernoulli inputs it is
    therefore sufficient to store the two endpoint transitions. -/
theorem realize_affinely (h : Affine B T) (x y : V) (t : ℚ) (ht : t ∈ Set.Icc 0 1) :
    beginAt T (B.mix t x y) = (1-t) • beginAt T x + t • beginAt T y ∧
    update T (B.mix t x y) = (1-t) • update T x + t • update T y ∧
    endAt T (B.mix t x y) = (1-t) • endAt T x + t • endAt T y := by
  refine ⟨?_,?_,?_⟩
  · apply Subtype.ext
    ext v
    by_cases hv : v=[]
    · simp [beginAt,state,residual,hv]
    · simpa [beginAt,state,residual,hv] using h [] v x y t ht
  · apply LinearMap.ext
    intro s
    apply Subtype.ext
    ext v
    by_cases hv : v=[]
    · simp [update,shift,hv]
    · simpa [update,shift,hv] using hull_affine h s [] v x y t ht
  · apply LinearMap.ext
    intro s
    simpa [endAt] using hull_affine h s [] [] x y t ht

end WordProbe
