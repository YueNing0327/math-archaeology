import Fawzi.BDimension

/-! # B: dimensions of the central compression spaces -/

namespace Fawzi.B

open Module Finset

variable {m h r : ℕ} (K : Type*) [Field K]

/-- Arbitrary values on the upper triangle determine a symmetric matrix. -/
def upperPositionCoordinates (r : ℕ) : symmetricSpace K r →ₗ[K] (↥(upperPositions r) → K) where
  toFun X p := X.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem upperPositionCoordinates_bijective (r : ℕ) :
    Function.Bijective (upperPositionCoordinates K r) := by
  constructor
  · intro X Y he
    have hu (i j : Fin r) (hij : i ≤ j) : X.val i j = Y.val i j :=
      congrFun he ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩⟩
    apply Subtype.ext
    ext i j
    rcases le_total i j with hij | hji
    · exact hu i j hij
    · exact (X.property.apply _ _).trans ((hu j i hji).trans (Y.property.apply _ _).symm)
  · intro f
    let e (i j : Fin r) : ↥(upperPositions r) :=
      ⟨(min i j,max i j),mem_filter.mpr ⟨mem_univ _,min_le_max⟩⟩
    let X := Matrix.of fun i j => f (e i j)
    have hs : X.IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      apply congrArg f
      apply Subtype.ext
      exact Prod.ext (min_comm j i) (max_comm j i)
    refine ⟨⟨X,hs⟩,?_⟩
    funext p
    apply congrArg f
    apply Subtype.ext
    have hp := (mem_filter.mp p.property).2
    exact Prod.ext (min_eq_left hp) (max_eq_right hp)

theorem finrank_symmetricSpace (r : ℕ) :
    finrank K (symmetricSpace K r) = r*(r+1)/2 := by
  let e := LinearEquiv.ofBijective _ (upperPositionCoordinates_bijective K r)
  rw [e.finrank_eq, finrank_pi, Fintype.card_coe, upperPositions_card]

def traceOnSymmetricSpace (r : ℕ) : symmetricSpace K r →ₗ[K] K where
  toFun X := X.val.trace
  map_add' X Y := Matrix.trace_add X.val Y.val
  map_smul' c X := Matrix.trace_smul c X.val

def symmetricTraceZeroEquiv (r : ℕ) :
    symmetricTraceZero K r ≃ₗ[K] (traceOnSymmetricSpace K r).ker where
  toFun X := ⟨⟨X.val,X.property.1⟩,X.property.2⟩
  invFun Y := ⟨Y.val.val,Y.val.property,Y.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_symmetricTraceZero (hr : 0 < r) :
    finrank K (symmetricTraceZero K r) = r*(r+1)/2 - 1 := by
  have hf : Function.Surjective (traceOnSymmetricSpace K r) := by
    intro c
    refine ⟨⟨c • lineMatrix K r 0 0,(lineMatrix_isSymm K r 0 0).smul _⟩,?_⟩
    change (c • lineMatrix K r 0 0).trace = c
    rw [Matrix.trace_smul, trace_firstLine K hr, smul_eq_mul, mul_one]
  have hdim := (traceOnSymmetricSpace K r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, finrank_self, finrank_symmetricSpace] at hdim
  rw [(symmetricTraceZeroEquiv K r).finrank_eq]
  omega

theorem finrank_momentSpace [CharZero K] (hm : m = 2*h+r) :
    finrank K (momentSpace K m h) = r*(r+1)/2 := by
  rw [(centralCompressionEquiv K hm).finrank_eq, finrank_symmetricSpace]

theorem finrank_momentKernel [CharZero K] (hm : m = 2*h+r) (hr : 0 < r) :
    finrank K (momentKernel K m h) = r*(r+1)/2 - 1 := by
  rw [(centralCompressionTraceZeroEquiv K hm).finrank_eq, finrank_symmetricTraceZero K hr]

end Fawzi.B
