import Fawzi.BGramExpansion
import Fawzi.BColoring
import Fawzi.BPairing

/-! # Linear independence of standard monomials on the symmetric rank cone

A standard monomial admits an antichain coloring. For the resulting term of the
Gram expansion, each column is a minimum-cost pairing of its endpoints and the
minimizer is unique. Hence a different monomial producing that same term has
strictly larger cost. No term order or independence of all Gram products is
assumed. -/

noncomputable section
namespace Fawzi.B

open MvPolynomial Finset

variable {m q : ℕ} {d e : Cell m →₀ ℕ}

/-- Edges assigned a given column, with their multiplicities. -/
def columnMultiplicity (f : CellCopies e → Fin q) (j : Fin q) : Cell m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p =>
    ∑ i : Fin (e p), if f ⟨p,i⟩ = j then 1 else 0

theorem columnMultiplicity_apply (f : CellCopies e → Fin q) (j : Fin q) (p : Cell m) :
    columnMultiplicity f j p = ∑ i : Fin (e p), if f ⟨p,i⟩ = j then 1 else 0 := rfl

theorem mem_columnMultiplicity {f : CellCopies e → Fin q} {j : Fin q} {p : Cell m}
    (hp : p ∈ (columnMultiplicity f j).support) :
    ∃ i : Fin (e p), f ⟨p,i⟩ = j := by
  by_contra! h
  exact (Finsupp.mem_support_iff.mp hp) (by simp [columnMultiplicity_apply, h])

theorem sum_columnMultiplicity (f : CellCopies e → Fin q) (p : Cell m) :
    ∑ j, columnMultiplicity f j p = e p := by
  simp only [columnMultiplicity_apply]
  rw [sum_comm]
  simp

theorem sum_columnCost (f : CellCopies e → Fin q) :
    ∑ j, pairingCost (columnMultiplicity f j) = pairingCost e := by
  unfold pairingCost
  rw [sum_comm]
  simp only [← sum_mul, sum_columnMultiplicity]

theorem gramExponent_endpoint (f : CellCopies e → Fin q) (i : Fin m) (j : Fin q) :
    gramExponent f (i,j) = endpointCount (columnMultiplicity f j) i := by
  rw [gramExponent, Finsupp.finsetSum_apply, Fintype.sum_sigma, endpointCount]
  refine sum_congr rfl fun p _ => ?_
  rw [columnMultiplicity_apply, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases hf : f ⟨p,k⟩ = j <;> simp [hf]

theorem Standard.nested_columns (he : Standard q e.support) :
    ∃ f : CellCopies e → Fin q, ∀ j, ∀ p ∈ (columnMultiplicity f j).support,
      ∀ r ∈ (columnMultiplicity f j).support, p.val.1 < r.val.1 → r.val.2 ≤ p.val.2 := by
  obtain ⟨c, hc⟩ := he.coloring
  let edge (t : CellCopies e) : e.support :=
    ⟨t.1, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt t.2.isLt))⟩
  refine ⟨c ∘ edge, ?_⟩
  intro j p hp r hr hpr
  obtain ⟨i, hi⟩ := mem_columnMultiplicity hp
  obtain ⟨k, hk⟩ := mem_columnMultiplicity hr
  exact le_of_not_gt fun h => hc (edge ⟨p,i⟩) (edge ⟨r,k⟩) hpr h (hi.trans hk.symm)

/-- A distinguished term: the same exponent from a no-costlier product
forces equality of edge multiplicities, not necessarily of labelings. -/
theorem Standard.separating_term (he : Standard q e.support) :
    ∃ f : CellCopies e → Fin q, ∀ d : Cell m →₀ ℕ, pairingCost d ≤ pairingCost e →
      ∀ g : CellCopies d → Fin q, gramExponent g = gramExponent f → d = e := by
  obtain ⟨f, hf⟩ := he.nested_columns
  refine ⟨f, ?_⟩
  intro d hd g hg
  have hp (j : Fin q) : pairingCost (columnMultiplicity f j) ≤ pairingCost (columnMultiplicity g j) ∧
      (pairingCost (columnMultiplicity f j) = pairingCost (columnMultiplicity g j) →
       columnMultiplicity f j = columnMultiplicity g j) := by
    refine pairing_optimal ?_ (hf j)
    intro i
    rw [← gramExponent_endpoint, ← gramExponent_endpoint, hg]
  have hall (j : Fin q) (_ : j ∈ univ) := (hp j).1
  have hsum := sum_le_sum hall
  rw [sum_columnCost, sum_columnCost] at hsum
  have hcost := (sum_eq_sum_iff_of_le hall).mp
    (by rw [sum_columnCost, sum_columnCost, le_antisymm hsum hd])
  ext p
  rw [← sum_columnMultiplicity g p, ← sum_columnMultiplicity f p]
  exact sum_congr rfl fun j hj => congrArg (fun x : Cell m →₀ ℕ => x p)
    ((hp j).2 (hcost j hj)).symm

/-- Standard monomials of all degrees are independent, over *any*
characteristic-zero field. The coefficient of the separating term counts
all its colorings, so the argument does not presuppose a unique coloring. -/
theorem standard_linearIndependent (K : Type*) [Field K] [CharZero K] (m q : ℕ) :
    LinearIndependent K (fun e : {d : Cell m →₀ ℕ // Standard q d.support} =>
      cellMonomial K q e.val) := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s c hc p hp
  by_contra hcp
  obtain ⟨e, he, hmax⟩ := (s.filter fun d => c d ≠ 0).exists_max_image
    (fun d => pairingCost d.val) ⟨p, mem_filter.mpr ⟨hp, hcp⟩⟩
  obtain ⟨hes, hce⟩ := mem_filter.mp he
  obtain ⟨f, hf⟩ := e.property.separating_term
  have hown := (coeff_coneGram_ne_zero_iff K e.val (gramExponent f)).mpr ⟨f, rfl⟩
  have hpol := congrArg (coneGram K m q) hc
  simp only [map_sum, map_smul, map_zero] at hpol
  have hcoef := congrArg (fun P : MvPolynomial (Fin m × Fin q) K => P.coeff (gramExponent f)) hpol
  simp only [coeff_sum, coeff_smul, smul_eq_mul] at hcoef
  rw [sum_eq_single_of_mem e hes] at hcoef
  · exact mul_ne_zero hce hown hcoef
  · intro d hd hde
    by_cases hcd : c d = 0
    · exact mul_eq_zero_of_left hcd _
    refine mul_eq_zero_of_right _ ?_
    by_contra hne
    obtain ⟨g,hg⟩ := (coeff_coneGram_ne_zero_iff K d.val (gramExponent f)).mp hne
    exact hde (Subtype.ext (hf d.val (hmax d (mem_filter.mpr ⟨hd,hcd⟩)) g hg))

/-- Fixed-degree version for the Hilbert function. -/
theorem standard_degree_linearIndependent (K : Type*) [Field K] [CharZero K] (m q k : ℕ) :
    LinearIndependent K (fun e : {d : Cell m →₀ ℕ // d.degree = k ∧ Standard q d.support} =>
      cellMonomial K q e.val) :=
  by
    let ι := {d : Cell m →₀ ℕ // d.degree = k ∧ Standard q d.support}
    let φ : ι → {d : Cell m →₀ ℕ // Standard q d.support} := fun e => ⟨e.val, e.property.2⟩
    have hinj : Function.Injective φ := by
      intro x y h
      have he := congrArg Subtype.val h
      exact Subtype.ext he
    exact (standard_linearIndependent K m q).comp φ hinj

end Fawzi.B
