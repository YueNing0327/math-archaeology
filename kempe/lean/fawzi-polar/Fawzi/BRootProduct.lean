import Fawzi.BProduct
import Mathlib.Algebra.Polynomial.Roots

/-!
## Symmetric rank degree: reconstruction from the prescribed roots

The multiplicities force exactly the triangular multiset of roots indexed by
0 ≤ i ≤ j < r. Normalization at r fixes the remaining scalar.
-/

noncomputable section
open Polynomial Finset
namespace Fawzi.B

private abbrev RootPair := (_j : ℕ) × ℕ

private def rootTriangle (r : ℕ) : Finset RootPair :=
  (range r).sigma fun j => range (j+1)

private def rootIndex (p : RootPair) : ℕ := p.2 + p.1 + 1

private def rootValue (r : ℕ) (p : RootPair) : ℝ := r - (rootIndex p : ℝ)

private theorem rootTriangle_card (r : ℕ) :
    (rootTriangle r).card = r * (r+1) / 2 := by
  have h : 2 * (rootTriangle r).card = r * (r+1) := by
    simp only [rootTriangle, card_sigma, card_range]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih]
      ring
  omega

private theorem rootValue_eq_iff {r : ℕ} {p q : RootPair} :
    rootValue r p = rootValue r q ↔ rootIndex p = rootIndex q := by
  simp only [rootValue, sub_right_inj, Nat.cast_inj]

/-- Min of the distances to the outer edges is injective on each
anti-diagonal, including the central one. -/
private theorem rootValue_fiber {r : ℕ} (p : RootPair) :
    ((rootTriangle r).filter (fun q => rootValue r p = rootValue r q)).card ≤
      (r - ((r - rootIndex p) + (rootIndex p - r)) + 1) / 2 := by
  rw [← card_range ((r - ((r - rootIndex p) + (rootIndex p - r)) + 1) / 2)]
  apply card_le_card_of_injOn (fun q => min q.2 (r - 1 - q.1))
  · intro q hq
    simp only [mem_coe, mem_filter, rootTriangle, mem_sigma, mem_range, rootValue_eq_iff,
      rootIndex] at hq ⊢
    omega
  · rintro ⟨j,i⟩ hp ⟨l,k⟩ hq he
    simp only [mem_coe, mem_filter, rootTriangle, mem_sigma, mem_range, rootValue_eq_iff,
      rootIndex] at hp hq he
    have : i = k := by omega
    have : j = l := by omega
    subst i j
    rfl

private theorem rootTriangle_le_roots {r : ℕ} {P : Polynomial ℝ} (hp : P ≠ 0)
    (hroot : ∀ a : ℕ, a < r → (X-C (a:ℝ)) ^ ((r-a+1)/2) ∣ P ∧
      (X+C (a:ℝ)) ^ ((r-a+1)/2) ∣ P) :
    (rootTriangle r).val.map (rootValue r) ≤ P.roots := by
  classical
  rw [Multiset.le_iff_count]
  intro b
  rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def, Polynomial.count_roots]
  by_cases h : ((rootTriangle r).filter (fun p => b = rootValue r p)).Nonempty
  · obtain ⟨p, hp'⟩ := h
    obtain ⟨hp₁, rfl⟩ := mem_filter.mp hp'
    apply (rootValue_fiber p).trans
    rw [le_rootMultiplicity_iff hp]
    simp only [rootTriangle, mem_sigma, mem_range] at hp₁
    have hbounds : 0 < rootIndex p ∧ rootIndex p < 2 * r := by unfold rootIndex; omega
    rcases le_total (rootIndex p) r with hs | hs
    · rw [Nat.sub_eq_zero_of_le hs, Nat.add_zero, rootValue, ← Nat.cast_sub hs]
      exact (hroot (r - rootIndex p) (by omega)).1
    · have hv : rootValue r p = -((rootIndex p - r : ℕ) : ℝ) := by
        rw [rootValue, Nat.cast_sub hs, neg_sub]
      rw [Nat.sub_eq_zero_of_le hs, Nat.zero_add, hv, map_neg, sub_neg_eq_add]
      exact (hroot (rootIndex p - r) (by omega)).2
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    exact Nat.zero_le _

theorem eval_degreeProduct_of_roots {r : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ r * (r+1) / 2) (hnorm : P.eval (r:ℝ) = 1)
    (hroot : ∀ a : ℕ, a < r → (X-C (a:ℝ)) ^ ((r-a+1)/2) ∣ P ∧
      (X+C (a:ℝ)) ^ ((r-a+1)/2) ∣ P) (q : ℕ) :
    P.eval ((q+r:ℕ):ℝ) = degreeProduct q r := by
  have hp : P ≠ 0 := by intro h; simp [h] at hnorm
  have hle := rootTriangle_le_roots hp hroot
  have hcard : ((rootTriangle r).val.map (rootValue r)).card = r * (r+1) / 2 := by
    rw [Multiset.card_map, ← card_def, rootTriangle_card]
  have heq := Multiset.eq_of_le_of_card_le hle
    ((P.card_roots'.trans hdeg).trans_eq hcard.symm)
  have htotal : P.roots.card = P.natDegree := le_antisymm P.card_roots'
    (hdeg.trans_eq (hcard.symm.trans (congrArg Multiset.card heq)))
  have hf := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C htotal
  rw [← heq, Multiset.map_map, ← prod_eq_multiset_prod] at hf
  have heval (x : ℝ) :
      P.eval x = P.leadingCoeff * ∏ p ∈ rootTriangle r, (x - rootValue r p) := by
    conv_lhs => rw [← hf]
    simp only [eval_mul, eval_C, eval_prod, Function.comp_apply, eval_sub, eval_X]
  have hd : degreeProduct q r = ∏ p ∈ rootTriangle r,
      (((q+r:ℕ):ℝ) - rootValue r p) / (r - rootValue r p) := by
    rw [degreeProduct, rootTriangle, prod_sigma]
    apply prod_congr rfl
    intro j _
    apply prod_congr rfl
    intro i _
    simp only [rootValue, rootIndex, Nat.cast_add, Nat.cast_one]
    ring_nf
  rw [heval] at hnorm ⊢
  rw [hd, prod_div_distrib]
  apply (eq_div_iff (right_ne_zero_of_mul (hnorm.trans_ne one_ne_zero))).mpr
  rw [mul_right_comm, hnorm, one_mul]

end Fawzi.B
