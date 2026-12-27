import Fawzi.BPencilEquation
import Mathlib.RingTheory.Ideal.GoingUp

/-! # B: actual image of the affine cone over the algebraically closed field

Module finiteness gives integrality. The ideal of any point on the
hypersurface then stays proper after extension to the cone. Taking a maximal
ideal upstairs and using the weak Nullstellensatz recovers a source point.
No identification of the image with its closure is assumed.
-/

open MvPolynomial
noncomputable section
namespace Fawzi.B

variable {m h : ℕ} {K : Type} [Field K] [IsAlgClosed K] [CharZero K]

theorem pencilCoordinates_integral (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m) :
    (aeval (R := K) (pencilCoordinates K m h)).toRingHom.IsIntegral := by
  let f := aeval (R := K) (pencilCoordinates K m h)
  have hf : Module.Finite ↥f.range (ConeRing K (Fin m) (2*h)) := by
    rw [show f.range = _ from aeval_range (R := K) (pencilCoordinates K m h)]
    exact pencil_projection_finite K h0 hm
  exact RingHom.IsIntegral.trans f.rangeRestrict.toRingHom
    (algebraMap f.range (ConeRing K (Fin m) (2*h)))
    (RingHom.isIntegral_of_surjective _ f.rangeRestrict_surjective)
    (algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.of_finite _ _))

theorem pencil_point_lifts (h0 : 0 < h) (hm : 2*h < m)
    (z : Option (PencilIndex m h) → K)
    (hz : ∀ P, aeval (pencilCoordinates K m h) P = 0 → eval z P = 0) :
    ∃ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm ∧ Y.rank ≤ 2*h ∧ projection K m h Y = z := by
  let f := (aeval (R := K) (pencilCoordinates K m h)).toRingHom
  let I := RingHom.ker (eval z)
  have hk : RingHom.ker f ≤ I := fun p hp => hz p hp
  have hI : I.map f ≠ ⊤ := fun he => RingHom.ker_ne_top (eval z)
    ((Ideal.map_eq_top_iff_of_ker_le f hk (pencilCoordinates_integral K h0 hm)).mp he)
  let g := coneQuotient K (Fin m) (2*h)
  obtain ⟨J,hJ,hlt⟩ := Ideal.exists_le_maximal _ (Ideal.comap_ne_top g hI)
  obtain ⟨x,hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
  have he (p : MvPolynomial (Fin m × Fin m) K) (hp : g p ∈ I.map f) : aeval x p = 0 := by
    rw [← mem_vanishingIdeal_singleton_iff, ← hx]
    exact hlt hp
  have hxcone : x ∈ symmetricRankCone K (Fin m) (2*h) := by
    apply rankCone_of_homogeneous_relations
    intro p hp _
    exact he p (hp.symm ▸ (I.map f).zero_mem)
  refine ⟨asMatrix x, hxcone.1, hxcone.2, ?_⟩
  funext i
  let P : MvPolynomial (Option (PencilIndex m h)) K := X i - C (z i)
  have hp : P ∈ I := by rw [RingHom.mem_ker]; simp [P]
  have hpg : g (aeval (pencilForms K m h) P) ∈ I.map f := by
    rw [← pencilCoordinates_eval]
    exact Ideal.mem_map_of_mem f hp
  have hq := he _ hpg
  rw [pencilForms_eval] at hq
  simpa [P, sub_eq_zero] using hq

/-- For a generator of the relation ideal, its entire complex zero set,
not just a Zariski-dense subset, is the affine cone image. -/
theorem pencil_image_iff (h0 : 0 < h) (hm : 2*h < m)
    {F : MvPolynomial (Option (PencilIndex m h)) K}
    (hk : ∀ P, aeval (pencilCoordinates K m h) P = 0 ↔ F ∣ P)
    (z : Option (PencilIndex m h) → K) :
    eval z F = 0 ↔ ∃ Y : Matrix (Fin m) (Fin m) K,
      Y.IsSymm ∧ Y.rank ≤ 2*h ∧ projection K m h Y = z := by
  constructor
  · intro hz
    apply pencil_point_lifts h0 hm
    intro P hp
    obtain ⟨Q,rfl⟩ := (hk P).mp hp
    rw [map_mul, hz, zero_mul]
  · rintro ⟨Y,hs,hr,rfl⟩
    exact (pencilCoordinates_eq_zero F).mp ((hk F).mpr dvd_rfl) Y hs hr

theorem pencil_closed_image (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (h0 : 0 < h) (hm : 2*h < m) :
    ∃ F : MvPolynomial (Option (PencilIndex m h)) K, Irreducible F ∧
      F.IsHomogeneous F.totalDegree ∧
      (∀ P, aeval (pencilCoordinates K m h) P = 0 ↔ F ∣ P) ∧
      ∀ z, eval z F = 0 ↔ ∃ Y : Matrix (Fin m) (Fin m) K,
        Y.IsSymm ∧ Y.rank ≤ 2*h ∧ projection K m h Y = z := by
  obtain ⟨F,hi,hh,hk,_⟩ := pencil_equation K h0 hm
  exact ⟨F,hi,hh,hk,pencil_image_iff h0 hm hk⟩

end Fawzi.B

