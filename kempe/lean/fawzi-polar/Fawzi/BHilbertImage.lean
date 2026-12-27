import Fawzi.BHilbert
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Hilbert function of the homogeneous image algebra of a hypersurface. -/

open MvPolynomial Module
namespace Fawzi.B

variable {K ι R : Type*} [Field K] [CommRing R] [Algebra K R]

theorem homogeneous_finrank_choose (K : Type*) [Field K] [Fintype ι]
    {n : ℕ} (hcard : Fintype.card ι = n + 1) (k : ℕ) :
    finrank K (homogeneousSubmodule ι K k) = (k+n).choose n := by
  classical
  let s : Set (ι →₀ ℕ) := {a | a.degree = k}
  let e : Sym ι k ≃ s := Sym.equivNatSum ι k
  let : Fintype s := Fintype.ofEquiv _ e
  rw [homogeneousSubmodule_eq_finsupp_supported, (AddMonoidAlgebra.supportedEquivFinsupp
    (R := K) (S := K) s).finrank_eq, finrank_finsupp_self, ← Fintype.card_congr e,
    Sym.card_sym_eq_choose, hcard, show n + 1 + k - 1 = k+n by omega, Nat.choose_symm_add]

/-- The degree-k kernel is exactly multiplication by F on degree k-d. -/
theorem homogeneous_kernel_image {v : ι → R} {F : MvPolynomial ι K} {d k : ℕ}
    (hh : F.IsHomogeneous d)
    (hker : ∀ Q : MvPolynomial ι K, aeval v Q = 0 ↔ F ∣ Q) (hk : d ≤ k) :
    (LinearMap.ker ((aeval v : MvPolynomial ι K →ₐ[K] R).toLinearMap.domRestrict
       (homogeneousSubmodule ι K k))).map (homogeneousSubmodule ι K k).subtype =
    (homogeneousSubmodule ι K (k-d)).map (LinearMap.mulLeft K F) := by
  apply le_antisymm
  · rintro _ ⟨P, hP, rfl⟩
    have he : aeval v (P : MvPolynomial ι K) = 0 := hP
    obtain ⟨Q, hQ⟩ := (hker _).mp he
    have hp : (F * Q).IsHomogeneous k := hQ ▸ (mem_homogeneousSubmodule k _).mp P.property
    change (P : MvPolynomial ι K) ∈ _
    rw [hQ, ← homogeneousComponent_eq_self hp]
    apply component_mul_mem (AlgHom.id K (MvPolynomial ι K)) hh Q
    intro j hj g hg
    have heq : j = k-d := by omega
    subst j
    exact ⟨g, hg, rfl⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    have hmul : (F * Q).IsHomogeneous k := by
      simpa only [Nat.add_sub_of_le hk] using hh.mul ((mem_homogeneousSubmodule _ _).mp hQ)
    exact ⟨⟨F * Q, hmul⟩, (hker _).mpr (dvd_mul_right F Q), rfl⟩

theorem imagePiece_finrank [Fintype ι] {v : ι → R} {F : MvPolynomial ι K} {n d k : ℕ}
    (hcard : Fintype.card ι = n + 1) (hF : F ≠ 0) (hh : F.IsHomogeneous d)
    (hker : ∀ Q : MvPolynomial ι K, aeval v Q = 0 ↔ F ∣ Q) (hk : d ≤ k) :
    finrank K (imagePiece (K := K) v k) = (k+n).choose n - (k-d+n).choose n := by
  let : Module.Finite K (homogeneousSubmodule ι K k) :=
    Module.Finite.of_fg (homogeneousSubmodule_fg _ _ _)
  have hinj : Function.Injective ((LinearMap.mulLeft K F).domRestrict
      (homogeneousSubmodule ι K (k-d))) := fun _ _ h =>
    Subtype.ext (mul_left_cancel₀ hF h)
  have hd := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict, ← homogeneous_kernel_image hh hker hk,
    Submodule.finrank_map_subtype_eq, homogeneous_finrank_choose K hcard] at hd
  have hdim := ((aeval v : MvPolynomial ι K →ₐ[K] R).toLinearMap.domRestrict
    (homogeneousSubmodule ι K k)).finrank_range_add_finrank_ker
  rw [hd, LinearMap.range_domRestrict, homogeneous_finrank_choose K hcard] at hdim
  rw [imagePiece_eq_map, sourcePiece]
  omega

end Fawzi.B
