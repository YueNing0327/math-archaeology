import Fawzi.Common
import Fawzi.BDehomogenize
import Fawzi.BHomogenize
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! B: a genuine irreducible component of the complex closure of the real polar
frontier. We use polynomial zero loci, not the ordinary topology on ℂⁿ. -/

noncomputable section
open MvPolynomial
namespace Fawzi.B

variable {ι : Type}

theorem signedChart_signedHomogenize (P : MvPolynomial ι ℝ) :
    signedChart (signedHomogenize P) = MvPolynomial.map Complex.ofRealHom P := by
  apply MvPolynomial.funext
  intro y
  rw [eval_signedChart, signedHomogenize_eval P _ (by simp)]
  simp

/-- Split coefficients, not input variables: no conjugation of the argument. -/
theorem complex_polynomial_split (Q : MvPolynomial ι ℂ) :
    ∃ A B : MvPolynomial ι ℝ, Q = MvPolynomial.map Complex.ofRealHom A +
      C Complex.I * MvPolynomial.map Complex.ofRealHom B := by
  refine ⟨∑ d ∈ Q.support, monomial d (Q.coeff d).re,
    ∑ d ∈ Q.support, monomial d (Q.coeff d).im, ?_⟩
  simp only [map_sum, map_monomial, Finset.mul_sum, C_mul_monomial, ← Finset.sum_add_distrib]
  conv => lhs; rw [← support_sum_monomial_coeff Q]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← map_add, mul_comm Complex.I]
  exact congrArg (monomial d) (Complex.re_add_im _).symm

/-- Embed the real topological frontier in complex coordinate space. -/
def realPolarFrontier [Fintype ι] (S : Set (ι → ℝ)) : Set (ι → ℂ) :=
  (fun x : ι → ℝ => Complex.ofRealHom ∘ x) '' frontier (polar S)

def complexPolarClosure [Fintype ι] (S : Set (ι → ℝ)) : Set (ι → ℂ) :=
  zeroLocus ℂ (vanishingIdeal ℂ (realPolarFrontier S))

variable [Fintype ι] {S : Set (ι → ℝ)} {F : MvPolynomial (Option ι) ℂ}

/-- A real nonzero equation is also a complex nonzero equation. -/
theorem polarIdeal_ne_bot (he : HasEquation S) :
    vanishingIdeal ℂ (realPolarFrontier S) ≠ ⊥ := by
  obtain ⟨P, hp, hv⟩ := he
  have h : MvPolynomial.map Complex.ofRealHom P ∈ vanishingIdeal ℂ (realPolarFrontier S) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [aeval_eq_eval, ← map_eval, hv x hx, map_zero]
  intro hb
  rw [hb, Ideal.mem_bot] at h
  apply hp
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [h, map_zero]

/-- Divisibility on real equations implies divisibility on the entire complex
vanishing ideal, including equations having only one nonzero coefficient part. -/
theorem polarIdeal_le_chart
    (hdiv : ∀ P, BoundaryEquation S P → F ∣ signedHomogenize P) :
    vanishingIdeal ℂ (realPolarFrontier S) ≤ Ideal.span {signedChart F} := by
  have hd (P : MvPolynomial ι ℝ) (hv : ∀ x ∈ frontier (polar S), eval x P = 0) :
      signedChart F ∣ MvPolynomial.map Complex.ofRealHom P := by
    by_cases hp : P = 0
    · rw [hp, map_zero]
      exact dvd_zero _
    rw [← signedChart_signedHomogenize]
    exact map_dvd signedChart (hdiv P ⟨hp, hv⟩)
  intro Q hQ
  obtain ⟨A, B, rfl⟩ := complex_polynomial_split Q
  have h (x : ι → ℝ) (hx : x ∈ frontier (polar S)) :
      eval x A = 0 ∧ eval x B = 0 := by
    have hs := mem_vanishingIdeal_iff.mp hQ _ ⟨x, hx, rfl⟩
    rw [aeval_eq_eval, map_add, map_mul, eval_C, ← map_eval, ← map_eval] at hs
    change (eval x A : ℂ) + Complex.I * (eval x B : ℂ) = 0 at hs
    simpa [Complex.ext_iff] using hs
  exact Ideal.mem_span_singleton.mpr
    (dvd_add (hd A (fun x hx => (h x hx).1))
      (dvd_mul_of_dvd_right (hd B (fun x hx => (h x hx).2)) _))

omit [Fintype ι] in
/-- A principal irreducible hypersurface containing the equations of a proper
closed set is a component. A smaller nonzero prime would have to contain an
irreducible which is divisible by, hence associated to, the given one. -/
theorem chart_minimalPrime {I : Ideal (MvPolynomial ι ℂ)} {f : MvPolynomial ι ℂ}
    (hf : Irreducible f) (hn : I ≠ ⊥) (hle : I ≤ Ideal.span {f}) :
    I.IsMinimalPrime (Ideal.span {f}) := by
  refine ⟨⟨(Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime, hle⟩, ?_⟩
  intro J hJ hsub
  have hne : J ≠ ⊥ := fun h => hn (le_bot_iff.mp (h ▸ hJ.2))
  obtain ⟨p, hp, hp'⟩ := hJ.1.exists_mem_prime_of_ne_bot hne
  have hfp := Ideal.mem_span_singleton.mp (hsub hp)
  exact J.span_singleton_le_iff_mem.mpr (J.mem_of_dvd
    (hf.dvd_symm hp'.irreducible hfp) hp)


/-- The zero-locus cover definition, with no topology imposed on ℂⁿ. -/
def ZariskiIrreducible (V : Set (ι → ℂ)) : Prop :=
  V.Nonempty ∧ ∀ I J : Ideal (MvPolynomial ι ℂ),
    V ⊆ zeroLocus ℂ I ∪ zeroLocus ℂ J → V ⊆ zeroLocus ℂ I ∨ V ⊆ zeroLocus ℂ J

omit [Fintype ι] in
theorem zariskiIrreducible_iff {V : Set (ι → ℂ)} :
    ZariskiIrreducible V ↔ (vanishingIdeal ℂ V).IsPrime := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    constructor
    · intro he
      have h1 : (1 : MvPolynomial ι ℂ) ∈ vanishingIdeal ℂ V := by rw [he]; exact Submodule.mem_top
      exact one_ne_zero ((map_one (aeval (R := ℂ) x)).symm.trans (h1 x hx))
    intro f g hfg
    have hc : V ⊆ zeroLocus ℂ (Ideal.span {f}) ∪ zeroLocus ℂ (Ideal.span {g}) := by
      intro y hy
      have he := hfg y hy
      rw [map_mul, mul_eq_zero] at he
      simpa only [Set.mem_union, zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        forall_eq] using he
    rcases h _ _ hc with hf | hg
    · exact Or.inl ((vanishingIdeal ℂ V).span_singleton_le_iff_mem.mp
        (le_zeroLocus_iff_le_vanishingIdeal.mp hf))
    · exact Or.inr ((vanishingIdeal ℂ V).span_singleton_le_iff_mem.mp
        (le_zeroLocus_iff_le_vanishingIdeal.mp hg))
  intro h
  constructor
  · by_contra hv
    exact h.ne_top (by rw [Set.not_nonempty_iff_eq_empty.mp hv, vanishingIdeal_empty])
  intro I J hc
  by_cases hi : I ≤ vanishingIdeal ℂ V
  · exact Or.inl (le_zeroLocus_iff_le_vanishingIdeal.mpr hi)
  right
  apply le_zeroLocus_iff_le_vanishingIdeal.mpr
  intro g hg
  by_contra hgn
  apply hi
  intro f hf
  apply Or.resolve_right (h.mem_or_mem (x := f) (y := g) ?_) hgn
  intro x hx
  rw [map_mul]
  rcases hc hx with hI | hJ
  · rw [hI f hf, zero_mul]
  · rw [hJ g hg, mul_zero]

/-- A component is maximal among all irreducible subsets, not just among the
hypersurfaces. In particular lower-dimensional sets cannot enlarge this one. -/
theorem zeroLocus_maximal_of_minimalPrime {I J : Ideal (MvPolynomial ι ℂ)}
    (h : I.IsMinimalPrime J) :
    Maximal (fun W => W ⊆ zeroLocus ℂ I ∧ ZariskiIrreducible W) (zeroLocus ℂ J) := by
  have hv : vanishingIdeal ℂ (zeroLocus ℂ J) = J :=
    (vanishingIdeal_zeroLocus_eq_radical _).trans h.isPrime.radical
  refine ⟨⟨zeroLocus_anti_mono h.le, zariskiIrreducible_iff.mpr (by rw [hv]; exact h.isPrime)⟩,
    ?_⟩
  intro W hW hsub
  apply le_zeroLocus_iff_le_vanishingIdeal.mpr
  exact h.2 ⟨zariskiIrreducible_iff.mp hW.2, le_zeroLocus_iff_le_vanishingIdeal.mp hW.1⟩
    ((vanishingIdeal_anti_mono hsub).trans_eq hv)

/-- The signed affine equation defines an actual irreducible branch of the
complex Zariski closure of the real polar frontier, of the full degree of F.
No claim about uniqueness of the branch is made. -/
theorem branch_of_signedHomogenize (hi : Irreducible F) (hf : F.IsHomogeneous F.totalDegree)
    (hx : ¬ X none ∣ F) (he : HasEquation S)
    (hdiv : ∀ P, BoundaryEquation S P → F ∣ signedHomogenize P) :
    Irreducible (signedChart F) ∧ (signedChart F).totalDegree = F.totalDegree ∧
    (vanishingIdeal ℂ (realPolarFrontier S)).IsMinimalPrime (Ideal.span {signedChart F}) ∧
    Maximal (fun W => W ⊆ complexPolarClosure S ∧ ZariskiIrreducible W)
      (zeroLocus ℂ (Ideal.span {signedChart F})) := by
  have hfi := signedChart_irreducible hi hf hx
  have hmin := chart_minimalPrime hfi (polarIdeal_ne_bot he) (polarIdeal_le_chart hdiv)
  exact ⟨hfi, signedChart_totalDegree hf hx, hmin, zeroLocus_maximal_of_minimalPrime hmin⟩


/-- Exact affine branch certificate, with both ideal and point-set statements. -/
def IsBoundaryBranch (S : Set (ι → ℝ)) (f : MvPolynomial ι ℂ) : Prop :=
  Irreducible f ∧
    (vanishingIdeal ℂ (realPolarFrontier S)).IsMinimalPrime (Ideal.span {f}) ∧
    Maximal (fun W => W ⊆ complexPolarClosure S ∧ ZariskiIrreducible W)
      (zeroLocus ℂ (Ideal.span {f}))

omit [Fintype ι] in
/-- Homogenizing in the actual total degree creates no artificial component at infinity. -/
theorem signedHomogenize_not_dvd_X {P : MvPolynomial ι ℝ} (hp : P ≠ 0) :
    ¬ X none ∣ signedHomogenize P := by
  rintro ⟨Q, hq⟩
  have hn := signedHomogenize_ne_zero hp
  have hd := signedHomogenize_totalDegree hp
  rw [hq] at hn hd
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) (right_ne_zero_of_mul hn), totalDegree_X] at hd
  have he := signedChart_signedHomogenize P
  have hX : signedChart (X (none : Option ι)) = 1 := by simp [signedChart]
  rw [hq, map_mul, hX, one_mul] at he
  have hd' := signedChart_totalDegree_le Q
  rw [he] at hd'
  have he' : (MvPolynomial.map Complex.ofRealHom P).totalDegree = P.totalDegree := by
    unfold totalDegree
    rw [support_map_of_injective _ Complex.ofReal_injective]
  rw [he'] at hd'
  omega

/-- Nonvacuity also rules out the homogenizing variable as a factor of F. -/
theorem boundary_branch (hi : Irreducible F) (hf : F.IsHomogeneous F.totalDegree)
    (he : HasEquation S) (hdiv : ∀ P, BoundaryEquation S P → F ∣ signedHomogenize P) :
    IsBoundaryBranch S (signedChart F) ∧ (signedChart F).totalDegree = F.totalDegree ∧
      DegreeBound S (fun d => F.totalDegree ≤ d) := by
  obtain ⟨P, hp⟩ := he
  have hx : ¬ X none ∣ F :=
    fun h => signedHomogenize_not_dvd_X hp.1 (h.trans (hdiv P hp))
  obtain ⟨hi', hd, hmin, hmax⟩ := branch_of_signedHomogenize hi hf hx ⟨P,hp⟩ hdiv
  refine ⟨⟨hi',hmin,hmax⟩, hd, ?_⟩
  intro Q hq
  exact (totalDegree_le_of_dvd_of_isDomain (hdiv Q hq)
    (signedHomogenize_ne_zero hq.1)).trans_eq (signedHomogenize_totalDegree hq.1)

end Fawzi.B
