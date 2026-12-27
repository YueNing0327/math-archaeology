import Fawzi.BFinitePencil
import Fawzi.BHilbert
import Fawzi.BConePrime
import Fawzi.BRecovery

/-! # B: a full-rank normal at one point suffices for the Hilbert sandwich

The denominator from Cramer's rule is nonzero at that one point. On the cone
we use only the polynomial identity for the numerator, not division by a
quantity presumed nonzero everywhere.
-/

open Matrix MvPolynomial
noncomputable section
namespace Fawzi.B

variable {K : Type*} [Field K] {m h : ℕ}

abbrev pencilForms (K : Type*) [Field K] (m h : ℕ) :
    Option (PencilIndex m h) → MvPolynomial (Fin m × Fin m) K :=
  traceForm ∘ coefficientMatrix K

theorem pencilCoordinates_eval (P : MvPolynomial (Option (PencilIndex m h)) K) :
    aeval (pencilCoordinates K m h) P =
      coneQuotient K (Fin m) (2*h) (aeval (pencilForms K m h) P) := by
  rw [comp_aeval_apply]
  rfl

theorem pencilForms_eval (P : MvPolynomial (Option (PencilIndex m h)) K)
    (x : Fin m × Fin m → K) : aeval x (aeval (pencilForms K m h) P) =
      eval (projection K m h (asMatrix x)) P := by
  rw [comp_aeval_apply]
  simp only [pencilForms, Function.comp_apply, traceForm_eval]
  rfl

theorem pencilCoordinates_eq_zero (P : MvPolynomial (Option (PencilIndex m h)) K) :
    aeval (pencilCoordinates K m h) P = 0 ↔
      ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
        eval (projection K m h Y) P = 0 := by
  rw [pencilCoordinates_eval, coneQuotient_eq_zero]
  simp only [pencilForms_eval]
  exact ⟨fun hp Y hs hr => hp (fun p => Y p.1 p.2) ⟨hs,hr⟩,
    fun hp x hx => hp _ hx.1 hx.2⟩

theorem pencilCoordinates_eq_mul (P D : MvPolynomial (Option (PencilIndex m h)) K)
    (i j : Fin m) (he : ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm →
      Y.rank ≤ 2*h → eval (projection K m h Y) P = eval (projection K m h Y) D * Y i j) :
    aeval (pencilCoordinates K m h) P =
      aeval (pencilCoordinates K m h) D * coneQuotient K (Fin m) (2*h) (X (i,j)) := by
  rw [pencilCoordinates_eval, pencilCoordinates_eval, ← map_mul, ← sub_eq_zero,
    ← map_sub, coneQuotient_eq_zero]
  intro x hx
  rw [map_sub, map_mul, aeval_X, pencilForms_eval, pencilForms_eval, sub_eq_zero]
  exact he _ hx.1 hx.2

def coneHilbert (K : Type*) [Field K] (m q n : ℕ) : ℕ :=
  Module.finrank K (sourcePiece (coneQuotient K (Fin m) q) n)

def pencilHilbert (K : Type*) [Field K] (m h n : ℕ) : ℕ :=
  Module.finrank K (imagePiece (K := K) (pencilCoordinates K m h) n)

theorem pencil_hilbert_shift [CharZero K] [IsAlgClosed K] (h0 : 0 < h) (hm : 2*h < m)
    (N : Matrix (Fin m) (Fin m) (MvPolynomial (Option (PencilIndex m h)) K)) {d : ℕ}
    (hN : ∀ i j, (N i j).IsHomogeneous d)
    (hann : ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
      N.map (eval (projection K m h Y)) * Y = 0)
    (Y₀ : Matrix (Fin m) (Fin m) K) (hs : Y₀.IsSymm) (hr : Y₀.rank ≤ 2*h)
    (hrank : m ≤ 2*h + (N.map (eval (projection K m h Y₀))).rank) :
    ∃ b n₀ : ℕ, ∀ n ≥ n₀,
      pencilHilbert K m h n ≤ coneHilbert K m (2*h) n ∧
      coneHilbert K m (2*h) n ≤ pencilHilbert K m h (n+b) := by
  classical
  obtain ⟨D,Q,_,hQ,hne,hrec⟩ := recover_of_normal (h := h) (projection K m h)
    (fun _ => momentZero_of_projection_zero h0 hm) N hN _ hm hrank
  have hD : aeval (pencilCoordinates K m h) D ≠ 0 := by
    intro hzero
    exact hne ((pencilCoordinates_eq_zero D).mp hzero Y₀ hs hr)
  have := vanishingIdeal_symmetricRankCone_isPrime K (Fin m) (2*h)
  refine hilbert_shift (coneQuotient K (Fin m) (2*h)) (pencilForms K m h)
    (fun i => traceForm_homogeneous _) (cone_center_zero _ (pencil_center_misses_cone h0 hm))
    (d := m*m*d) hD ?_
  rintro ⟨i,j⟩
  rw [imagePiece_eq_map]
  refine ⟨Q i j, hQ i j, ?_⟩
  exact pencilCoordinates_eq_mul _ _ i j fun Y hsym hlow =>
    hrec Y hsym (hann Y hsym hlow) i j

end Fawzi.B
