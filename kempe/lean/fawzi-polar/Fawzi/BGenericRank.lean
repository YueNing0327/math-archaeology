import Fawzi.BPencilRecovery

/-! # B: exact generic rank of the normal

Compression determinants give explicit principal open sets. We first show that
every nonempty such open contains a full-rank source point, then transport
each pointwise rank witness to such a point. This handles the lower rank strata
without assuming that the normal has maximal rank everywhere.
-/

noncomputable section
namespace Fawzi.B
open Matrix MvPolynomial

variable {K : Type*} [Field K] {m h q r : ℕ} {ι : Type*}

def normalMinor (L : Matrix (Fin r) (Fin m) K) (U : Matrix (Fin m) (Fin r) K)
    (N : Matrix (Fin m) (Fin m) (MvPolynomial ι K)) : MvPolynomial ι K :=
  (L.map C * N * U.map C).det

theorem normalMinor_eval (L : Matrix (Fin r) (Fin m) K) (U : Matrix (Fin m) (Fin r) K)
    (N : Matrix (Fin m) (Fin m) (MvPolynomial ι K)) (z : ι → K) :
    eval z (normalMinor L U N) = (L * N.map (eval z) * U).det := by
  rw [normalMinor, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
  simp [Matrix.map_map, Function.comp_def]

theorem normalMinor_homogeneous (L : Matrix (Fin r) (Fin m) K) (U : Matrix (Fin m) (Fin r) K)
    (N : Matrix (Fin m) (Fin m) (MvPolynomial ι K)) {d : ℕ}
    (hN : ∀ i j, (N i j).IsHomogeneous d) :
    (normalMinor L U N).IsHomogeneous (r*d) := by
  let T := L.map C * N * U.map C
  have ht (i j : Fin r) : (T i j).IsHomogeneous d := by
    unfold T
    rw [Matrix.mul_apply]
    apply IsHomogeneous.sum
    intro k _
    rw [mul_comm, Matrix.mul_apply, Matrix.map_apply]
    apply IsHomogeneous.C_mul
    apply IsHomogeneous.sum
    intro a _
    exact (hN a k).C_mul _
  simpa [normalMinor, T] using det_homogeneous T (fun _ => d) ht

theorem rank_of_compression {L : Matrix (Fin r) (Fin m) K} {U : Matrix (Fin m) (Fin r) K}
    {Y : Matrix (Fin m) (Fin m) K} (hd : (L * Y * U).det ≠ 0) : r ≤ Y.rank := by
  have hr := (Matrix.rank_mul_le_left (L * Y) U).trans (Matrix.rank_mul_le_right L Y)
  rwa [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hr

theorem cone_contains_full_rank (K : Type*) [Field K] (hm : q ≤ m) :
    ∃ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm ∧ Y.rank = q := by
  let U : Matrix (Fin m) (Fin q) K := Matrix.of fun i j =>
    if i = j.castLE hm then 1 else 0
  have he : Uᵀ * U = 1 := by
    ext i j
    simp [Matrix.mul_apply, U, Matrix.one_apply, eq_comm, Function.swap]
  have hdet : (Uᵀ * (U * Uᵀ) * U).det ≠ 0 := by
    rw [← Matrix.mul_assoc, he, Matrix.one_mul, he, Matrix.det_one]
    exact one_ne_zero
  have hcone := gram_mem_symmetricRankCone U
  exact ⟨U * Uᵀ, hcone.1, le_antisymm hcone.2 (rank_of_compression hdet)⟩

variable [CharZero K] [IsAlgClosed K]

theorem full_rank_in_pencil_open (hm : 2*h < m)
    (D : MvPolynomial (Option (PencilIndex m h)) K)
    (hD : aeval (pencilCoordinates K m h) D ≠ 0) :
    ∃ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm ∧ Y.rank = 2*h ∧
      eval (projection K m h Y) D ≠ 0 := by
  obtain ⟨Z, hs, hr⟩ := cone_contains_full_rank K hm.le
  obtain ⟨L, U, he⟩ := rank_compression Z
  by_contra! hn
  have hv : eval (fun ij => Z ij.1 ij.2) (compressionDet L U) = 0 := by
    refine dense_pencil_open D hD (compressionDet L U) ?_ Z hs hr.le
    intro Y hY hrY hne
    rw [← aeval_eq_eval, compressionDet_eval]
    change (L * Y * U).det = 0
    by_contra hnon
    exact hne (hn Y hY (le_antisymm hrY (hr ▸ rank_of_compression hnon)))
  rw [← aeval_eq_eval, compressionDet_eval] at hv
  change (L * Z * U).det = 0 at hv
  rw [he, Matrix.det_one] at hv
  exact one_ne_zero hv


variable (N : Matrix (Fin m) (Fin m) (MvPolynomial (Option (PencilIndex m h)) K))

theorem pencil_normal_rank_le (hm : 2*h < m)
    (hann : ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
      N.map (eval (projection K m h Y)) * Y = 0)
    (Y : Matrix (Fin m) (Fin m) K) (hs : Y.IsSymm) (hr : Y.rank ≤ 2*h) :
    (N.map (eval (projection K m h Y))).rank + 2*h ≤ m := by
  let S := N.map (eval (projection K m h Y))
  obtain ⟨L, U, he⟩ := rank_compression S
  have hD : aeval (pencilCoordinates K m h) (normalMinor L U N) ≠ 0 := by
    intro hz
    have hy := (pencilCoordinates_eq_zero _).mp hz Y hs hr
    rw [normalMinor_eval, he, Matrix.det_one] at hy
    exact one_ne_zero hy
  obtain ⟨Z, hZ, hrZ, hn⟩ := full_rank_in_pencil_open hm _ hD
  rw [normalMinor_eval] at hn
  have hle := Matrix.rank_add_rank_le_card_of_mul_eq_zero (hann Z hZ hrZ.le)
  rw [Fintype.card_fin, hrZ] at hle
  exact (Nat.add_le_add_right (rank_of_compression hn) _).trans hle

theorem pencil_normal_rank_generic (hm : 2*h < m)
    {d : ℕ} (hN : ∀ i j, (N i j).IsHomogeneous d)
    (hann : ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
      N.map (eval (projection K m h Y)) * Y = 0)
    (Y₀ : Matrix (Fin m) (Fin m) K) (hs : Y₀.IsSymm) (hr : Y₀.rank ≤ 2*h)
    (hrank : m ≤ 2*h + (N.map (eval (projection K m h Y₀))).rank) :
    ∃ D : MvPolynomial (Option (PencilIndex m h)) K,
      D.IsHomogeneous ((m-2*h)*d) ∧ aeval (pencilCoordinates K m h) D ≠ 0 ∧
      ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
        eval (projection K m h Y) D ≠ 0 →
        (N.map (eval (projection K m h Y))).rank = m - 2*h := by
  let S := N.map (eval (projection K m h Y₀))
  obtain ⟨L, U, he⟩ := rank_compression S
  have hle := pencil_normal_rank_le N hm hann Y₀ hs hr
  have hs' : S.rank = m - 2*h := by unfold S; omega
  refine ⟨normalMinor L U N, ?_, ?_, ?_⟩
  · rw [← hs']
    exact normalMinor_homogeneous L U N hN
  · intro hz
    have hy := (pencilCoordinates_eq_zero _).mp hz Y₀ hs hr
    rw [normalMinor_eval, he, Matrix.det_one] at hy
    exact one_ne_zero hy
  · intro Y hY hrY hn
    rw [normalMinor_eval] at hn
    have hu := pencil_normal_rank_le N hm hann Y hY hrY
    have hl := rank_of_compression hn
    omega

end Fawzi.B
