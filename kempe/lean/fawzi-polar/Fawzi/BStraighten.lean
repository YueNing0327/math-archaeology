import Fawzi.BCellMonomial
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Order.Preorder.Finite

/-!
# Straightening on the symmetric rank cone

Use a minor with strictly increasing row and column indices from the support.
Its diagonal term has strictly larger weight than every other term, even after
folding all coordinates into the upper triangle, since the weight i*j is symmetric.
The relation holds in the actual vanishing-ideal quotient over any field.
-/

open Finset Matrix MvPolynomial

noncomputable section
namespace Fawzi.B

variable {m q d : ℕ}

private def upperCell (p : Fin m × Fin m) : Cell m :=
  ⟨(min p.1 p.2, max p.1 p.2), min_le_max⟩

private lemma upperCell_val (p : Cell m) : upperCell p.val = p := by
  apply Subtype.ext
  simp only [upperCell, min_eq_left p.property, max_eq_right p.property]

private lemma upper_eval {K : Type*} [Field K] (x : Fin m × Fin m → K)
    (hx : (asMatrix x).IsSymm) (i j : Fin m) :
    x (upperCell (i,j)).val = x (i,j) := by
  rcases le_total i j with h|h
  · simp only [upperCell, min_eq_left h, max_eq_right h]
  · simp only [upperCell, min_eq_right h, max_eq_left h]
    exact hx.apply i j

private def cellWeight (p : Cell m) : ℕ := p.val.1.val * p.val.2.val

private lemma upperCell_weight (i j : Fin m) :
    cellWeight (upperCell (i,j)) = i.val * j.val := by
  rcases le_total i j with h|h
  · simp only [cellWeight, upperCell, min_eq_left h, max_eq_right h]
  · simp only [cellWeight, upperCell, min_eq_right h, max_eq_left h, mul_comm]

private def minorExponent (f : Fin d → Cell m) (σ : Equiv.Perm (Fin d)) : Cell m →₀ ℕ :=
  ∑ i, Finsupp.single (upperCell ((f (σ i)).val.1, (f i).val.2)) 1

private lemma minor_degree (f : Fin d → Cell m) (σ : Equiv.Perm (Fin d)) :
    (minorExponent f σ).degree = d := by
  simp [minorExponent, Finsupp.degree_single]

private lemma minor_weight (f : Fin d → Cell m) (σ : Equiv.Perm (Fin d)) :
    Finsupp.weight cellWeight (minorExponent f σ) =
      ∑ i, (f (σ i)).val.1.val * (f i).val.2.val := by
  simp only [minorExponent, map_sum, Finsupp.weight_single, one_smul, upperCell_weight]

private lemma minor_weight_lt (f : Fin d → Cell m)
    (hr : StrictMono (fun i => (f i).val.1)) (hc : StrictMono (fun i => (f i).val.2))
    (σ : Equiv.Perm (Fin d)) (hσ : σ ≠ 1) :
    Finsupp.weight cellWeight (minorExponent f σ) <
      Finsupp.weight cellWeight (minorExponent f 1) := by
  rw [minor_weight, minor_weight]
  have h₁ := Fin.val_strictMono.comp hr
  have h₂ := Fin.val_strictMono.comp hc
  apply ((h₁.monotone.monovary h₂.monotone).sum_comp_perm_mul_lt_sum_mul_iff
    (σ := σ)).mpr
  intro h
  have hmono : StrictMono σ := by
    intro i j hij
    refine lt_of_le_of_ne (h₁.le_iff_le.mp (h (h₂ hij))) ?_
    exact fun he => hij.ne (σ.injective he)
  exact hσ (Equiv.ext fun i => congrFun hmono.eq_id i)

private lemma diagonal_divides (e : Cell m →₀ ℕ) (f : Fin d → Cell m)
    (hf : ∀ i, f i ∈ e.support) (hr : StrictMono (fun i => (f i).val.1)) :
    minorExponent f 1 ≤ e := by
  have hinj : Function.Injective f := fun _ _ h => hr.injective
    (congrArg (fun c : Cell m => c.val.1) h)
  intro p
  simp only [minorExponent, Equiv.Perm.one_apply, Prod.mk.eta, upperCell_val, Finset.sum_apply']
  by_cases hp : ∃ i, f i = p
  · obtain ⟨i,rfl⟩ := hp
    rw [sum_eq_single_of_mem i (mem_univ _), Finsupp.single_eq_same]
    · exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (hf i))
    intro j _ hji
    exact Finsupp.single_eq_of_ne (fun h => hji (hinj h.symm))
  · push Not at hp
    rw [sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (hp i).symm]
    exact Nat.zero_le _

/-- The signed permutation expansion of a (q+1)-minor vanishes in the quotient. -/
private lemma minor_relation (K : Type*) [Field K] (f : Fin (q+1) → Cell m) :
    ∑ σ : Equiv.Perm (Fin (q+1)), (Equiv.Perm.sign σ : ℤ) •
      cellMonomial K q (minorExponent f σ) = 0 := by
  unfold cellMonomial
  simp only [← map_zsmul, ← map_sum]
  apply coneQuotient_eq_zero.mpr
  intro x hx
  let A := (asMatrix x).submatrix (fun i => (f i).val.1) (fun j => (f j).val.2)
  have hdet : A.det = 0 := by
    by_contra h
    have hr : A.rank ≤ q := ((asMatrix x).rank_submatrix_le _ _).trans hx.2
    rw [rank_of_det_ne_zero h, Fintype.card_fin] at hr
    exact Nat.not_succ_le_self _ hr
  rw [← hdet, Matrix.det_apply]
  simp only [map_sum, map_zsmul, Units.smul_def, minorExponent, monomial_sum_one, map_prod]
  refine sum_congr rfl fun σ _ => ?_
  congr 1
  refine prod_congr rfl fun i _ => ?_
  change aeval x (rename Subtype.val (X _)) = _
  rw [rename_X, aeval_X]
  exact upper_eval x hx.1 _ _

private lemma to_upper_triangle (K : Type*) [Field K] (q : ℕ)
    (p : MvPolynomial (Fin m × Fin m) K) :
    coneQuotient K (Fin m) q (rename Subtype.val (rename upperCell p)) =
      coneQuotient K (Fin m) q p := by
  rw [← sub_eq_zero, ← map_sub]
  apply coneQuotient_eq_zero.mpr
  intro x hx
  have he : (aeval (R := K) x).comp ((rename Subtype.val).comp (rename upperCell)) =
      aeval x := by
    apply MvPolynomial.algHom_ext
    rintro ⟨i,j⟩
    simp only [AlgHom.comp_apply, rename_X, aeval_X]
    exact upper_eval x hx.1 i j
  rw [map_sub, sub_eq_zero]
  exact DFunLike.congr_fun he p

/-- Straightening terminates by a natural-valued weight, without assuming
that distinct permutations give distinct terms in the symmetric ring. -/
theorem cellMonomial_mem_span_standard (K : Type*) [Field K] (q k : ℕ)
    (e : Cell m →₀ ℕ) (he : e.degree = k) :
    cellMonomial K q e ∈ Submodule.span K
      (cellMonomial K q '' {a : Cell m →₀ ℕ | a.degree = k ∧ Standard q a.support}) := by
  let W := Submodule.span K
    (cellMonomial K q '' {a : Cell m →₀ ℕ | a.degree = k ∧ Standard q a.support})
  change cellMonomial K q e ∈ W
  generalize hn : Finsupp.weight cellWeight e = n
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    by_cases hs : Standard q e.support
    · exact Submodule.subset_span ⟨e, ⟨he, hs⟩, rfl⟩
    obtain ⟨f,hf,hr,hc⟩ := not_not.mp hs
    let t := e - minorExponent f 1
    have ht : t + minorExponent f 1 = e := tsub_add_cancel_of_le (diagonal_divides e f hf hr)
    have hd : t.degree + (q+1) = k := by
      rw [← minor_degree f 1, ← map_add, ht, he]
    have hwt : Finsupp.weight cellWeight t +
        Finsupp.weight cellWeight (minorExponent f 1) = n := by
      rw [← map_add, ht, hn]
    have hrel := congrArg (fun z => cellMonomial K q t * z) (minor_relation K f)
    simp only [mul_zero, Finset.mul_sum, mul_smul_comm, ← cellMonomial_add] at hrel
    rw [← add_sum_erase _ _ (mem_univ 1), Equiv.Perm.sign_one, Units.val_one, one_smul,
      ht, add_eq_zero_iff_eq_neg] at hrel
    rw [hrel]
    apply W.neg_mem
    refine W.sum_mem fun σ hσ => ?_
    apply zsmul_mem
    refine ih _ ?_ _ ?_ rfl
    · rw [map_add, ← hwt]
      exact Nat.add_lt_add_left (minor_weight_lt f hr hc σ (mem_erase.mp hσ).1) _
    · rw [map_add, minor_degree, hd]

/-- Degree k in the whole cone coordinate ring is spanned by the degree-k
standard upper-triangular monomials. -/
theorem sourcePiece_eq_span_standard (K : Type*) [Field K] (m q k : ℕ) :
    sourcePiece (coneQuotient K (Fin m) q) k = Submodule.span K
      (cellMonomial K q '' {e : Cell m →₀ ℕ | e.degree = k ∧ Standard q e.support}) := by
  apply le_antisymm
  · rintro _ ⟨p, hp, rfl⟩
    change p.IsHomogeneous k at hp
    change coneQuotient K (Fin m) q p ∈ _
    rw [← to_upper_triangle K q p]
    let g := rename upperCell p
    have hg : g.IsHomogeneous k := hp.rename_isHomogeneous
    change coneQuotient K (Fin m) q (rename Subtype.val g) ∈ _
    rw [← g.support_sum_monomial_coeff, map_sum, map_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    have hd : e.degree = k := by
      rw [Finsupp.degree_eq_weight_one]
      exact hg (MvPolynomial.mem_support_iff.mp he)
    have ht : monomial e (g.coeff e) = g.coeff e • monomial e (1 : K) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [ht, map_smul, map_smul]
    exact Submodule.smul_mem _ _ (cellMonomial_mem_span_standard K q k e hd)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨e, ⟨he, _⟩, rfl⟩
    rw [← he]
    exact cellMonomial_mem K q e

end Fawzi.B
