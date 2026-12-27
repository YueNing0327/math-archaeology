import Fawzi.BWRoots
import Fawzi.BWDet
import Fawzi.BMaximalCount
import Fawzi.BRootProduct
import Fawzi.BPreserveCount

/-! Degree of the symmetric determinantal cone from its Hilbert function. -/

namespace Fawzi.B

theorem chooseDetSum_product (q r : ℕ) :
    chooseDetSum r (q+r) = degreeProduct q r := by
  obtain ⟨P, hdeg, he⟩ := chooseDetSum_degree r
  let v := chooseVectorPoly r
  have h (i j : ℕ) : v.eval (i:ChooseExterior r) * v.eval (j:ChooseExterior r) =
      -(v.eval (j:ChooseExterior r) * v.eval (i:ChooseExterior r)) := by
    simpa only [v, chooseVectorPoly_eval] using chooseVector_anticomm r i j
  have h0 (i : ℕ) : v.eval (i:ChooseExterior r) * v.eval (i:ChooseExterior r) = 0 := by
    simpa only [v, chooseVectorPoly_eval] using chooseVector_sq_zero r i
  have hP (n : ℕ) : P.eval (n:ℝ) = chooseTop r ((wedgePoly v r).eval n) := by
    rw [he, wedgePoly_eval]
    simp only [v, chooseVectorPoly_eval]
    exact (chooseTop_wedgeSum r n).symm
  rw [← he]
  refine eval_degreeProduct_of_roots hdeg ((he r).trans (chooseDetSum_self r)) ?_ q
  intro a _
  obtain ⟨hp, hn⟩ := wedge_order v h h0 a r
  refine ⟨transfer_root_power _ _ P hP a _ hp, ?_⟩
  simpa only [map_neg, sub_neg_eq_add] using
    transfer_root_power _ _ P hP (-(a:ℝ)) ((r-a+1)/2) hn

theorem maximal_count_product {q m : ℕ} (h : q ≤ m) :
    (Nat.card {s : Finset (Cell m) // Standard q s ∧
      s.card = m*(m+1)/2-(m-q)*(m-q+1)/2} : ℝ) = degreeProduct q (m-q) := by
  rw [maximal_card_chooseDetSum_of_le h, ← chooseDetSum_product, Nat.add_sub_of_le h]

theorem pencil_degree_product {m h : ℕ} (h0 : 0 < h) (hm : 2*h < m)
    {F : MvPolynomial (Option (PencilIndex m h)) ℂ}
    (hF : F ≠ 0) (hh : F.IsHomogeneous F.totalDegree)
    (hker : ∀ Q, MvPolynomial.aeval (pencilCoordinates ℂ m h) Q = 0 ↔ F ∣ Q) :
    (F.totalDegree : ℝ) = degreeProduct (2*h) (m-2*h) := by
  rw [pencil_degree_card h0 hm hF hh hker, maximal_count_product hm.le]

end Fawzi.B


namespace Fawzi.B

/-- Normalized Hilbert leading coefficient of the unprojected rank cone. -/
theorem symmetric_cone_degree {m q : ℕ} (hle : q ≤ m) {n : ℕ}
    (he : n = m*(m+1)/2 - (m-q)*(m-q+1)/2) (hn : 0 < n) :
    ∃ P : Polynomial ℝ, (∀ k : ℕ, 0 < k → P.eval (k : ℝ) = coneHilbert ℂ m q k) ∧
      P.natDegree ≤ n-1 ∧ P.coeff (n-1) =
        degreeProduct q (m-q) / (n-1).factorial := by
  have hbound : ∀ s : Finset (Cell m), Standard q s → s.card ≤ n :=
    fun _ hs => he.symm ▸ hs.card_le
  refine ⟨standardHilbert m q, fun _ hk => standardHilbert_eval_cone ℂ _ _ hk,
    standardHilbert_natDegree hbound, ?_⟩
  rw [standardHilbert_coeff hn hbound, he, maximal_count_product hle]

end Fawzi.B
