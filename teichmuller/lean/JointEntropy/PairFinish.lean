import JointEntropy.PairRows
import JointEntropy.PairSuper

/-! Cross-height pairing with a genuinely capped error. Finite row range
suffices for all (scaled or unscaled) grid tests. The row parameter need
not be discrete and labels are not sorted on the physical axis. -/
open Set MeasureTheory
open scoped ENNReal
namespace JointEntropy.Pairing
variable {U : Set ℝ} {I : ℝ → Set ℝ} {R : ℝ} {φ m w : ℝ → ℝ} {P : Plan}

theorem finite_labels (hu : volume U ≠ ⊤)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hf : (range I).Finite) (G : Set ℝ → ℝ) :
    IntegrableOn (fun y => G (I y)) U := by
  classical
  let := hf.fintype
  let g (a : range I) := {y | I y = a.val}.indicator (fun _ => G a.val)
  have hi (a : range I) (_ : a ∈ Finset.univ) : Integrable (g a) (volume.restrict U) :=
    (integrableOn_const hu).integrable.indicator (Comp.finite_row_fiber hI hf a.val)
  refine (integrable_finsetSum _ hi).congr (.of_forall fun y => ?_)
  let b : range I := ⟨I y,mem_range_self y⟩
  change (∑ i, g i y) = _
  rw [Finset.sum_eq_single b]
  · exact indicator_of_mem (show y ∈ {z | I z = b.val} from rfl) _
  · intro a _ hab
    exact indicator_of_notMem (show y ∉ {z | I z = a.val} from
      fun he => hab (Subtype.ext (Eq.symm he))) _
  · simp

theorem paired_compression (hc : Controlled P φ m) (hd : 0 < P.d)
    (hU : MeasurableSet U) (hu : volume U ≠ ⊤)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hf : (range I).Finite) (hw : IntegrableOn w U) :
    (∫ x, total P φ w (transverse U I x)) ≤
      (∫ x, total P φ w (transverse U (bottomRows I) x)) +
      P.μ*(∫ y in U, min (volume.real (I y)) (2*Real.log 2/P.d*height P.d (I y))) := by
  have h₀ : total P φ w ∅ = 0 := by simp [total, bill, curve]
  have h := Comp.paired_rows P.hμ hU hu hI hs hf h₀
    (fun _ _ hA hB ha hb => total_pair hc hA hB (measure_ne_top_of_subset ha hu)
      (measure_ne_top_of_subset hb hu) (hw.mono_set ha) (hw.mono_set hb))
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ P.hμ))
  exact integral_mono (finite_labels hu hI hf (fun A => volume.real (A \ Ioo 0 (volume.real A))))
    (finite_labels hu hI hf (fun A => min (volume.real A) (2*Real.log 2/P.d*height P.d A)))
    (fun y => moved hd (measurable_prodMk_left hI)
      (measure_ne_top_of_subset (hs y) measure_Ioo_lt_top.ne))

end JointEntropy.Pairing
