import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-! Codimension-one images, without assuming a degree formula or a generic
fiber formula. The argument works for coordinates valued in any integral domain. -/

namespace Fawzi.B

open Polynomial in
/-- Regard one variable as the polynomial variable and all others as coefficients.
Coprimeness over the coefficient field is impossible at a common generic root. -/
theorem relation_dvd_aux {S A : Type} [CommRing S] [IsDomain S] [IsGCDMonoid S]
    [CommRing A] [IsDomain A] (ψ : Polynomial S →+* A)
    (hinj : Function.Injective (ψ.comp C)) {P Q : Polynomial S}
    (hp : Irreducible P) (hpzero : ψ P = 0) (hqzero : ψ Q = 0) : P ∣ Q := by
  have hd : P.natDegree ≠ 0 := by
    intro hd
    have h : P.coeff 0 = 0 := by
      apply hinj
      rw [map_zero (ψ.comp C), RingHom.comp_apply, ← eq_C_of_natDegree_eq_zero hd, hpzero]
    exact hp.ne_zero ((eq_C_of_natDegree_eq_zero hd).trans (by rw [h, map_zero]))
  let K := FractionRing S
  let L := FractionRing A
  let f := (algebraMap A L).comp ψ
  have hfc : Function.Injective (f.comp C) := (IsFractionRing.injective A L).comp hinj
  let g : K →+* L := IsFractionRing.lift hfc
  let e := eval₂RingHom g (f X)
  have hef : e.comp (mapRingHom (algebraMap S K)) = f := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change eval₂ g (f X) ((C a).map (algebraMap S K)) = f (C a)
      rw [map_C, eval₂_C]
      exact IsFractionRing.lift_algebraMap (K := K) hfc a
    · simp [e]
  have hroot (R : Polynomial S) (hr : ψ R = 0) : e (R.map (algebraMap S K)) = 0 := by
    change e.comp (mapRingHom (algebraMap S K)) R = 0
    rw [hef, show f R = (algebraMap A L) (ψ R) from rfl, hr, map_zero]
  have hpr := hp.isPrimitive hd
  have hirr : Irreducible (P.map (algebraMap S K)) :=
    hpr.irreducible_iff_irreducible_map_fraction_map.mp hp
  apply hpr.dvd_of_fraction_map_dvd_fraction_map (K := K)
  apply hirr.dvd_iff_not_isCoprime.mpr
  intro hc
  obtain ⟨u, v, h⟩ := hc.map e
  rw [hroot P hpzero, hroot Q hqzero, mul_zero, mul_zero, zero_add] at h
  exact zero_ne_one h

open MvPolynomial
variable {ι R A : Type} [Field R] [CommRing A] [IsDomain A] [Algebra R A]

theorem relation_dvd (v : ι → A) (j : ι)
    (hind : AlgebraicIndependent R (fun i : {i // i ≠ j} => v i))
    {P Q : MvPolynomial ι R} (hp : Irreducible P) (hpzero : aeval v P = 0)
    (hqzero : aeval v Q = 0) : P ∣ Q := by
  classical
  let J := {i // i ≠ j}
  let e := (optionEquivLeft R J).symm.trans (renameEquiv R (Equiv.optionSubtypeNe j))
  let ψ := (aeval (R := R) v).toRingHom.comp e.toRingEquiv.toRingHom
  have he : ψ.comp Polynomial.C = (aeval (R := R) (fun i : J => v i.val)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ψ,e]
    · intro i
      simp [ψ,e]
      exact congrArg v (Equiv.optionSubtypeNe_some j i)
  have hi : Function.Injective (ψ.comp Polynomial.C) := by rw [he]; exact hind
  have hp' : Irreducible (e.symm P) := (MulEquiv.irreducible_iff _).mpr hp
  have hdiv : e.symm P ∣ e.symm Q := by
    apply relation_dvd_aux ψ hi hp'
    · change aeval v (e (e.symm P)) = 0
      rw [e.apply_symm_apply, hpzero]
    · change aeval v (e (e.symm Q)) = 0
      rw [e.apply_symm_apply, hqzero]
  simpa only [e.apply_symm_apply] using map_dvd e hdiv

theorem principal_relation (v : ι → A) (j : ι)
    (hind : AlgebraicIndependent R (fun i : {i // i ≠ j} => v i))
    (hrel : ¬AlgebraicIndependent R v) :
    ∃ F : MvPolynomial ι R, Irreducible F ∧ ∀ Q, aeval v Q = 0 ↔ F ∣ Q := by
  have hk : RingHom.ker (aeval (R := R) v) ≠ ⊥ :=
    fun h => hrel ((RingHom.injective_iff_ker_eq_bot _).mpr h)
  obtain ⟨F,hF,hp⟩ := (RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot hk
  have hf : aeval v F = 0 := RingHom.mem_ker.mp hF
  refine ⟨F,hp.irreducible,fun Q => ⟨relation_dvd v j hind hp.irreducible hf, ?_⟩⟩
  rintro ⟨G, rfl⟩
  rw [map_mul, hf, zero_mul]


/-- Adjoin a scalar parameter T and replace every variable Xᵢ by T Xᵢ. -/
noncomputable def radialPolynomial :
    MvPolynomial ι R →+* Polynomial (MvPolynomial ι R) :=
  eval₂Hom (Polynomial.C.comp C) fun i => Polynomial.C (X i) * Polynomial.X

theorem radialPolynomial_homogeneous {P : MvPolynomial ι R} {d : ℕ}
    (h : P.IsHomogeneous d) :
    radialPolynomial P = Polynomial.monomial d P := by
  change eval₂ (Polynomial.C.comp C) (fun i => Polynomial.C (X i) * Polynomial.X) P = _
  have hx : eval₂ C X P = P := aeval_X_left_apply P
  conv => rhs; rw [← Polynomial.C_mul_X_pow_eq_monomial, ← hx]
  rw [eval₂_eq, eval₂_eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support hs, RingHom.comp_apply, map_mul, map_prod, map_pow, mul_assoc]

theorem radialPolynomial_coeff (P : MvPolynomial ι R) (n : ℕ) :
    (radialPolynomial P).coeff n = homogeneousComponent n P := by
  conv => lhs; rw [← sum_homogeneousComponent P]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [fun i => radialPolynomial_homogeneous (homogeneousComponent_isHomogeneous i P),
    Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · next h =>
    have hn := Nat.le_of_not_lt (mt Finset.mem_range.mpr h)
    exact (homogeneousComponent_eq_zero _ _ hn).symm

/-- A factor of a nonzero homogeneous polynomial is homogeneous. For the
radial substitution, degree minus trailing degree is additive and nonnegative. -/
theorem homogeneous_of_dvd {F P : MvPolynomial ι R} {d : ℕ}
    (h : F ∣ P) (hp : P ≠ 0) (hh : P.IsHomogeneous d) :
    F.IsHomogeneous F.totalDegree := by
  classical
  obtain ⟨G, rfl⟩ := h
  have hf := left_ne_zero_of_mul hp
  have he := radialPolynomial_homogeneous hh
  rw [map_mul] at he
  have hn : radialPolynomial F * radialPolynomial G ≠ 0 := by
    rw [he, Ne, Polynomial.monomial_eq_zero_iff]
    exact hp
  have hl := left_ne_zero_of_mul hn
  have hr := right_ne_zero_of_mul hn
  have heq : (radialPolynomial F).natDegree = (radialPolynomial F).natTrailingDegree := by
    have hq : (radialPolynomial F * radialPolynomial G).natDegree =
        (radialPolynomial F * radialPolynomial G).natTrailingDegree := by
      rw [he, Polynomial.natTrailingDegree_monomial hp, Polynomial.natDegree_monomial, ite_eq_right hp]
    rw [Polynomial.natDegree_mul hl hr, Polynomial.natTrailingDegree_mul hl hr] at hq
    have := (radialPolynomial F).natTrailingDegree_le_natDegree
    have := (radialPolynomial G).natTrailingDegree_le_natDegree
    omega
  let n := (radialPolynomial F).natDegree
  have hs : F = homogeneousComponent n F := by
    conv => lhs; rw [← sum_homogeneousComponent F]
    apply Finset.sum_eq_single n
    · intro i _ hi
      rw [← radialPolynomial_coeff]
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_eq heq)
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt hi
    · intro h
      exact homogeneousComponent_eq_zero _ _ (Nat.le_of_not_lt (mt Finset.mem_range.mpr h))
  have hhf : F.IsHomogeneous n := hs.symm ▸ homogeneousComponent_isHomogeneous _ _
  rw [hhf.totalDegree hf]
  exact hhf

/-- Euler's identity precludes an identically singular principal equation in
characteristic zero. A nonzero partial derivative has too small a degree to vanish. -/
theorem nonzero_generic_partial [Fintype ι] [CharZero R] (v : ι → A)
    {F : MvPolynomial ι R} (hn : F ≠ 0) (hh : F.IsHomogeneous F.totalDegree)
    (hgen : ∀ Q, aeval v Q = 0 ↔ F ∣ Q) :
    ∃ i, aeval v (pderiv i F) ≠ 0 := by
  have hd : 0 < F.totalDegree := by
    by_contra! he
    have h := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero he)
    have hv := (hgen F).mpr (dvd_refl _)
    rw [h, aeval_C] at hv
    exact hn (h.trans (by rw [(algebraMap R A).injective (hv.trans (map_zero _).symm), map_zero]))
  by_contra! hz
  have hzero (i : ι) : pderiv i F = 0 := by
    by_contra h
    have hle := totalDegree_le_of_dvd_of_isDomain ((hgen _).mp (hz i)) h
    have hlt := (hh.pderiv (i := i)).totalDegree_le
    omega
  have he := hh.sum_X_mul_pderiv
  simp only [hzero, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at he
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hn he.symm

theorem principal_homogeneous_relation [Fintype ι] [CharZero R] (v : ι → A) (j : ι)
    (hind : AlgebraicIndependent R (fun i : {i // i ≠ j} => v i))
    (hrel : ∃ P : MvPolynomial ι R, P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ aeval v P = 0) :
    ∃ F : MvPolynomial ι R, Irreducible F ∧ F.IsHomogeneous F.totalDegree ∧
      (∀ Q, aeval v Q = 0 ↔ F ∣ Q) ∧ ∃ i, aeval v (pderiv i F) ≠ 0 := by
  obtain ⟨P, hp, hh, hv⟩ := hrel
  obtain ⟨F, hf, he⟩ := principal_relation v j hind
    (fun h => hp (h.eq_zero_of_aeval_eq_zero _ hv))
  have hg := homogeneous_of_dvd ((he P).mp hv) hp hh
  exact ⟨F, hf, hg, he, nonzero_generic_partial v hf.ne_zero hg he⟩

end Fawzi.B
