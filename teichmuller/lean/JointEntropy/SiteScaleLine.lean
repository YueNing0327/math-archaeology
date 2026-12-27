import JointEntropy.SiteLocalDefs

/-! All fibers, including empty ones, on the clipped cube. -/
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp
variable {d m : ℕ} [NeZero m] {t : ℝ}

theorem sum_width (ht : t ∈ Ioc (0:ℝ) 1) : (∑ i : Fin m, width i t) = t := by
  have ha : frac (univ : Set (Fin m)) = 1 := by
    simp [frac, NeZero.ne m]
  have hu := strip_lower (isLowerSet_univ (α := Fin m))
  rw [ha] at hu
  have he : cut (univ : Set (Fin m)) t =ᵐ[volume] Ioo 0 t := by
    filter_upwards [hu] with x hx
    change (x ∈ strip (univ : Set (Fin m)) ∧ x ∈ Ioo 0 t) ↔ x ∈ Ioo 0 t
    exact ⟨fun h => h.2,fun h => ⟨hx.mpr (Ioo_subset_Ioo_right ht.2 h),h⟩⟩
  have h : len (univ : Set (Fin m)) t = t := by
    rw [len,measureReal_congr he,Real.volume_real_Ioo_of_le ht.1.le, sub_zero]
  simpa [len_sum] using h

theorem shrink_all (d m : ℕ) [NeZero m] (ht : t ∈ Ioc (0:ℝ) 1) :
    shrinkRegion (univ : Set (Cell d m)) t =ᵐ[volume] unit d := by
  let S := (univ : Set (Cell d m))
  have hf : volume (unit d) ≠ ⊤ := by rw [unit_volume]; simp
  have he : totalArea S t = t^d := by
    have he' := Fintype.prod_sum (κ := fun _ : Fin d => Fin m) (fun _ i => width i t)
    simpa [S,totalArea,weightSum,mass,sum_width ht] using he'.symm
  have hsub := shrink_sub S ht.1
  apply ae_eq_of_subset_of_measure_ge hsub _ (shrink_region_meas S t).nullMeasurableSet hf
  refine le_of_eq ((measureReal_eq_measureReal_iff hf (measure_ne_top_of_subset hsub hf)).mp ?_)
  apply mul_left_cancel₀ (pow_pos ht.1 d).ne'
  rw [scaled_area S ht.1,he]
  simp [measureReal_def,unit_volume]

theorem mass_axes (D : Set (Cell d m)) (k : Fin d) (F : Set (Fin m) → ℝ)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    (∑ x, mass x t * F (line D k x)) = axes k t (fun x => t*F (line D k x)) := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply mul_left_cancel₀ hm
  rw [axes,← mul_assoc,mul_one_div_cancel hm,one_mul,← sum_update k]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hu (i : Fin m) : mass (update x k i) t = omitMass x k t * width i t := by
    rw [mass,← Finset.prod_erase_mul _ _ (Finset.mem_univ k),update_self]
    refine congrArg (· * width i t) (Finset.prod_congr rfl ?_)
    intro j hj
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  simp_rw [hu, line_update,← Finset.sum_mul,← Finset.mul_sum,sum_width ht,mul_assoc]

theorem scale_line (D : Set (Cell d m)) (k : Fin d) (F : Set ℝ → ℝ)
    (ht : t ∈ Ioc (0:ℝ) 1) :
    t^d * (∫ u in unit d, F (fiber (shrinkRegion D t) k u)) =
    axes k t (fun x => t * F (dilation t⁻¹ (cut (line D k x) t))) := by
  have he (x : Cell d m) :
      EqOn (fun y => F (fiber (shrinkRegion D t) k y))
        (fun _ => F (dilation t⁻¹ (cut (line D k x) t))) (shrinkBox x t) :=
    fun _ hy => congrArg F (shrink_fiber D ht.1 k hy)
  have hi (x : Cell d m) : IntegrableOn (fun y => F (fiber (shrinkRegion D t) k y))
      (shrinkBox x t) :=
    (integrableOn_const (measure_ne_top_of_subset
      (show shrinkBox x t ⊆ unit d from fun _ hy =>
        shrink_sub univ ht.1 (mem_shrinkRegion.mpr ⟨x,mem_univ _,hy⟩))
      (by rw [unit_volume];simp))).congr_fun (he x).symm (shrink_box_meas x t)
  have hc : (⋃ x : Cell d m, shrinkBox x t) =ᵐ[volume] unit d := by
    simpa [shrinkRegion] using shrink_all d m ht
  have hd : Pairwise (Disjoint on fun x : Cell d m => shrinkBox x t) :=
    fun _ _ h => shrink_disjoint ht.1 h
  rw [← setIntegral_congr_set hc, integral_iUnion_fintype (fun x => shrink_box_meas x t) hd hi,
    Finset.mul_sum, ← mass_axes D k (fun A => F (dilation t⁻¹ (cut A t))) ht]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hmass := shrink_integral ht.1 x (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one,mass_eq] at hmass
  rw [setIntegral_congr_fun (shrink_box_meas x t) (he x), setIntegral_const, smul_eq_mul,
    ← mul_assoc,← hmass]

end JointEntropy.Grid.Site
