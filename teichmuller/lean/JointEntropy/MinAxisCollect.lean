import JointEntropy.MinAxisPlaneDefs

open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Site Ramp Quart
variable {m d : ℕ} [NeZero m] {p : ℝ}

omit [NeZero m] in
theorem angles_int (hp : 1<p) (I : Rows m) (l : Fin m) :
    IntegrableOn (fun x => angles p x I) (segment l) :=
  integrable_finsetSum _ fun z _ => ((scaled_cont hp (I z)).mono
    (show Icc (0:ℝ) 1 ⊆ Ici 0 from Icc_subset_Ici_self)).integrableOn_Icc.mono_set
      ((segment_sub l).trans Ioo_subset_Icc_self)

theorem collect_angles (hp : 1<p) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d)
    {k : Fin (d+1)} (hki : k ≠ i) :
    (∑ a : Cell (d+1) m, (1/(m:ℝ))*∫ x in segment (a i), angles p x (plane A a (i.succAbove j) k)) =
    angular p A i j := by
  let f (a : Cell (d+1) m) :=
    ∫ x in segment (a i), scaled p (line A (i.succAbove j) a) x
  have hsum (a : Cell (d+1) m) :
      (∫ x in segment (a i), angles p x (plane A a (i.succAbove j) k)) = ∑ z, f (update a k z) := by
    unfold angles
    rw [integral_finsetSum]
    · simp only [f,plane,update_of_ne hki.symm]
    · intro z _
      exact ((scaled_cont hp _).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
        ((segment_sub _).trans Ioo_subset_Icc_self)
  simp_rw [hsum]
  rw [← Finset.mul_sum,sum_update,← mul_assoc,one_div_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0),one_mul]
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  rw [← e.sum_comp f,Fintype.sum_prod_type,angular]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Site.tax]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (∫ x in segment ((i.insertNth r a : Cell (d+1) m) i),
    scaled p (line A (i.succAbove j) (i.insertNth r a)) x) = _
  have he : line A (i.succAbove j) (i.insertNth r a) =
      line (sectionAt (slices A i) r) j a := by
    ext s
    simp only [line,← Fin.insertNth_update,sectionAt,slices,mem_ofPred_eq]
  rw [Fin.insertNth_apply_same,he,span,inter_eq_self_of_subset_left (segment_sub r)]

theorem collect_wall (A : Set (Cell (d+1) m)) (i j : Fin (d+1)) (l : Fin d) :
    (∑ a : Cell (d+1) m, ∫ _x in segment (a i), B (poor (plane A a j (j.succAbove l))) 1) =
      position (badBase (tracks A j)) l := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) j)
  simp only [setIntegral_const,smul_eq_mul,segment_length]
  rw [← e.sum_comp (fun a => 1/(m:ℝ) * B (poor (plane A a j (j.succAbove l))) 1),
    Fintype.sum_prod_type,position]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he (r : Fin m) : poor (plane A (e (a,r)) j (j.succAbove l)) =
      line (badBase (tracks A j)) l a := by
    change poor (plane A (j.insertNth r a) j (j.succAbove l)) = _
    ext s
    simp only [poor,plane,line,mem_ofPred_eq,← Fin.insertNth_update,Fin.update_insertNth]
    rfl
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0), one_mul]

end JointEntropy.Grid.MinAxis
