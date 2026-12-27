import Fawzi.BNormal
import Fawzi.BPencilExact
import Fawzi.BPencilHilbert

/-! # B: homogeneous rational inverse of the specified projection

The denominator is nonzero on a dense open set of the cone. The resulting
projective injectivity is asserted only for fibers over that open set.
-/

noncomputable section
namespace Fawzi.B
open Matrix MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {m h : ℕ}

/-- Every polynomial that vanishes off the exceptional locus vanishes on the cone. -/
theorem dense_pencil_open [IsAlgClosed K]
    (D : MvPolynomial (Option (PencilIndex m h)) K)
    (hD : aeval (pencilCoordinates K m h) D ≠ 0)
    (P : MvPolynomial (Fin m × Fin m) K)
    (hv : ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
      eval (projection K m h Y) D ≠ 0 → eval (fun ij => Y ij.1 ij.2) P = 0)
    (Y : Matrix (Fin m) (Fin m) K) (hs : Y.IsSymm) (hr : Y.rank ≤ 2*h) :
    eval (fun ij => Y ij.1 ij.2) P = 0 := by
  have := vanishingIdeal_symmetricRankCone_isPrime K (Fin m) (2*h)
  have he : aeval (pencilCoordinates K m h) D * coneQuotient K (Fin m) (2*h) P = 0 := by
    rw [pencilCoordinates_eval, ← map_mul, coneQuotient_eq_zero]
    intro x hx
    rw [map_mul, pencilForms_eval]
    by_cases hz : eval (projection K m h (asMatrix x)) D = 0
    · rw [hz, zero_mul]
    · exact mul_eq_zero_of_right _ (hv _ hx.1 hx.2 hz)
  exact coneQuotient_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hD) _
    (show (fun ij => Y ij.1 ij.2) ∈ symmetricRankCone K (Fin m) (2*h) from ⟨hs, hr⟩)

/- Uniqueness after aligning two nonzero representatives of a projective image. -/
omit [CharZero K] in
theorem projective_unique_of_cramer
    {d : ℕ} (D : MvPolynomial (Option (PencilIndex m h)) K)
    (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Option (PencilIndex m h)) K))
    (hD : D.IsHomogeneous d) (hQ : ∀ i j, (Q i j).IsHomogeneous (d+1))
    {Y Z : Matrix (Fin m) (Fin m) K}
    (hy : ∀ i j, eval (projection K m h Y) (Q i j) = eval (projection K m h Y) D * Y i j)
    (hz : ∀ i j, eval (projection K m h Z) (Q i j) = eval (projection K m h Z) D * Z i j)
    (hn : eval (projection K m h Y) D ≠ 0)
    (t : K) (ht : t ≠ 0) (he : projection K m h Z = t • projection K m h Y) :
    Z = t • Y := by
  ext i j
  have h := hz i j
  rw [he, (hQ i j).eval_smul, hD.eval_smul, hy, pow_succ] at h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero d ht) hn)
  rw [← h, Matrix.smul_apply, smul_eq_mul, mul_assoc, mul_assoc, mul_left_comm t]


/-- Dense open rational reconstruction and uniqueness of the whole fiber over
each point of this open piece. All entries of the inverse have degree one
under simultaneous scaling of the homogeneous coordinates. -/
def HasPencilInverse (K : Type*) [Field K] (m h : ℕ) : Prop :=
  ∃ (d : ℕ) (D : MvPolynomial (Option (PencilIndex m h)) K)
    (Q : Matrix (Fin m) (Fin m) (MvPolynomial (Option (PencilIndex m h)) K)),
    D.IsHomogeneous d ∧ (∀ i j, (Q i j).IsHomogeneous (d+1)) ∧
    aeval (pencilCoordinates K m h) D ≠ 0 ∧
    (∀ P : MvPolynomial (Fin m × Fin m) K,
      (∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
        eval (projection K m h Y) D ≠ 0 → eval (fun ij => Y ij.1 ij.2) P = 0) →
      ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
        eval (fun ij => Y ij.1 ij.2) P = 0) ∧
    ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
      eval (projection K m h Y) D ≠ 0 →
      (∀ i j, eval (projection K m h Y) (Q i j) / eval (projection K m h Y) D = Y i j) ∧
      ∀ Z : Matrix (Fin m) (Fin m) K, Z.IsSymm → Z.rank ≤ 2*h →
        ∀ t : K, t ≠ 0 → projection K m h Z = t • projection K m h Y → Z = t • Y

theorem pencil_inverse_of_normal [IsAlgClosed K] (h0 : 0 < h) (hm : 2*h < m)
    (F : MvPolynomial (Option (PencilIndex m h)) K) (hh : F.IsHomogeneous F.totalDegree)
    (hf : ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
      eval (projection K m h Y) F = 0)
    (Y₀ : Matrix (Fin m) (Fin m) K) (hs : Y₀.IsSymm) (hr : Y₀.rank ≤ 2*h)
    (hrank : m ≤ 2*h + ((normal (coefficientMatrix K) F).map
      (eval (projection K m h Y₀))).rank) :
    HasPencilInverse K m h := by
  classical
  let L := projection K m h
  let A := @coefficientMatrix K _ m h
  obtain ⟨D,Q,hD,hQ,hne,hrec⟩ := recover_of_normal L
    (fun _ => momentZero_of_projection_zero h0 hm) (normal A F)
    (normal_homogeneous A hh) (L Y₀) hm hrank
  have hden : aeval (pencilCoordinates K m h) D ≠ 0 := by
    intro hz
    exact hne ((pencilCoordinates_eq_zero D).mp hz Y₀ hs hr)
  have hid (Y : Matrix (Fin m) (Fin m) K) (hY : Y.IsSymm) (hrY : Y.rank ≤ 2*h) :
      ∀ i j, eval (L Y) (Q i j) = eval (L Y) D * Y i j :=
    hrec Y hY (normal_mul (coefficientMatrix_isSymm K) L (fun _ _ => rfl) F hf Y hY hrY)
  refine ⟨_, D, Q, hD, hQ, hden, dense_pencil_open D hden, ?_⟩
  intro Y hY hrY hn
  constructor
  · intro i j
    apply (div_eq_iff hn).mpr
    exact (hid Y hY hrY i j).trans (mul_comm _ _)
  · intro Z hZ hrZ
    exact projective_unique_of_cramer D Q hD hQ (hid Y hY hrY) (hid Z hZ hrZ) hn

end Fawzi.B
