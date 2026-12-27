import JointEntropy.PentWallHoles
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
variable {d m : ℕ} [NeZero m] {p : ℝ}
def spanSum (A : Set (Cell (d+1) m)) (i : Fin (d+1)) := ∑ x, left (slices A i x)
theorem incoming (hp : 1 < p) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :
    PentProjection.angular p A i j ≤ gamma p * spanSum A (i.succAbove j) := by
  refine (PentProjection.angular_le hp A i j).trans ?_
  let r := i.succAbove j
  have he : (∑ x, ∑ a, left (line (sectionAt (slices A i) a) j x)) = (m:ℝ)*spanSum A r := by
    let e (l : Fin (d+1)) : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) l
    trans ∑ x, left (line A r x)
    · rw [← (e i).sum_comp (fun x => left (line A r x)),Fintype.sum_prod_type,Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => congrArg left ?_
      ext b
      simp only [e,Fin.insertNthEquiv_apply,r,line,sectionAt,slices,mem_ofPred_eq,Fin.insertNth_update]
    rw [← (e r).sum_comp (fun x => left (line A r x)),Fintype.sum_prod_type]
    simp only [e,Fin.insertNthEquiv_apply,line,slices,Fin.update_insertNth,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,spanSum]
  refine le_trans (b := (1/(m:ℝ))*gamma p * ∑ x, ∑ a, left (line (sectionAt (slices A i) a) j x)) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [span,inter_eq_self_of_subset_left (segment_sub a)]
    let S := line (sectionAt (slices A i) a) j x
    have hi : IntegrableOn (Site.scaled p S) (segment a) :=
      ((Site.scaled_cont hp S).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        ((segment_sub a).trans Ioo_subset_Icc_self)
    have hc : IntegrableOn (fun _ => gamma p * left S) (segment a) := integrableOn_const measure_Ioo_lt_top.ne
    refine le_trans (setIntegral_mono_on hi hc (segment_measurable a) (fun t ht =>
      scaled_holes hp S ⟨(segment_sub a ht).1,(segment_sub a ht).2.le⟩)) ?_
    rw [setIntegral_const,smul_eq_mul,segment_length,← mul_assoc]
  rw [he]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  unfold r; field_simp; exact le_rfl
end JointEntropy.Grid.PentWall
