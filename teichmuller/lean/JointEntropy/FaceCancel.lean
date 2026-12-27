import JointEntropy.BoxRegion
import Mathlib.MeasureTheory.Measure.Sub

/-! Total variation across the seam of two stacked boxes. The bottom of
the smaller box cancels exactly the part of the old top it occupies. -/
noncomputable section
open MeasureTheory Set
namespace Teichmuller

variable {n : ℕ} {l u l' u' : Point n}

/-- The smaller bottom face is the restriction of the larger top face
to the transverse open intervals of the smaller box. -/
theorem boxFace_restrict (k : Fin n) (hbottom : l' k = u k)
    (hsub : ∀ i, i ≠ k → l i ≤ l' i ∧ u' i ≤ u i) :
    boxFace l' u' k (l' k) =
      (boxFace l u k (u k)).restrict
        (univ.pi (fun i => if i = k then univ else Ioo (l' i) (u' i))) := by
  rw [boxFace, boxFace, Measure.restrict_pi_pi]
  apply congrArg Measure.pi
  funext i
  by_cases hi : i = k
  · subst i
    simp [hbottom]
  · rw [Function.update_of_ne hi, Function.update_of_ne hi, ite_eq_right hi, side,
      side, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo (hsub i hi).1 (hsub i hi).2)]

theorem boxFace_sub (k : Fin n) (hbottom : l' k = u k)
    (hsub : ∀ i, i ≠ k → l i ≤ l' i ∧ u' i ≤ u i) :
    boxFace l' u' k (l' k) ≤ boxFace l u k (u k) := by
  rw [boxFace_restrict k hbottom hsub]
  exact Measure.restrict_le_self

private theorem stack_singular (k : Fin n) (hlt : l k < u' k) :
    boxFace l u k (l k) ⟂ₘ boxFace l' u' k (u' k) := by
  refine ⟨{x : Point n | x k = u' k}, measurableSet_eq_fun (measurable_pi_apply k)
    measurable_const, ?_, ?_⟩
  · have h : ∀ᵐ x ∂boxFace l u k (l k), x k ≠ u' k :=
      (boxFace_ae_eq l u k (l k)).mono fun _ hx => hx ▸ hlt.ne
    simpa using ae_iff.mp h
  · exact ae_iff.mp (boxFace_ae_eq l' u' k (u' k))

/-- Exact identity: the lower edge of the stack is disjoint from both
its new upper edge and the uncovered portion of the old one. -/
theorem boxFace_cancel_eq (h : ∀ i, l i < u i) (h' : ∀ i, l' i < u' i)
    (k : Fin n) (hbottom : l' k = u k)
    (hsub : ∀ i, i ≠ k → l i ≤ l' i ∧ u' i ≤ u i) :
    ((boxRegion l u h).derivative k + (boxRegion l' u' h').derivative k).totalVariation
      + boxFace l' u' k (l' k) =
    ((boxRegion l u h).derivative k).totalVariation + boxFace l' u' k (u' k) := by
  let A := boxFace l u k (l k)
  let B := boxFace l u k (u k)
  let C := boxFace l' u' k (l' k)
  let D := boxFace l' u' k (u' k)
  have hBC : B - C + C = B := Measure.sub_add_cancel_of_le (boxFace_sub k hbottom hsub)
  have hAD : A ⟂ₘ D := stack_singular k ((h k).trans (hbottom ▸ h' k))
  have hAB : A ⟂ₘ B - C := (boxFace_mutuallySingular k (h k)).mono le_rfl Measure.sub_le
  let J : JordanDecomposition (Point n) := ⟨A, B - C + D, hAB.add_right hAD⟩
  have hs : (boxRegion l u h).derivative k + (boxRegion l' u' h').derivative k =
      J.toSignedMeasure := by
    change A.toSignedMeasure - B.toSignedMeasure + (C.toSignedMeasure - D.toSignedMeasure) =
      A.toSignedMeasure - (B - C + D).toSignedMeasure
    have he : (B - C).toSignedMeasure + C.toSignedMeasure = B.toSignedMeasure := by
      rw [← Measure.toSignedMeasure_add, Measure.toSignedMeasure_eq_toSignedMeasure_iff]
      exact hBC
    rw [Measure.toSignedMeasure_add, ← he]
    abel
  rw [hs, boxRegion_totalVariation, SignedMeasure.totalVariation,
    JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change A + (B - C + D) + C = A + B + D
  rw [add_assoc A, add_right_comm (B-C) D C, hBC, add_assoc]

theorem boxFace_cancel (h : ∀ i, l i < u i) (h' : ∀ i, l' i < u' i)
    (k : Fin n) (hbottom : l' k = u k)
    (hsub : ∀ i, i ≠ k → l i ≤ l' i ∧ u' i ≤ u i) :
    ((boxRegion l u h).derivative k + (boxRegion l' u' h').derivative k).totalVariation
      + boxFace l' u' k (l' k) ≤
    ((boxRegion l u h).derivative k).totalVariation + boxFace l' u' k (u' k) :=
  (boxFace_cancel_eq h h' k hbottom hsub).le

end Teichmuller
