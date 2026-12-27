import JointEntropy.GridDefs

/-! Resampling one of the independent coordinates of the physical unit
cube. In dimension zero its product measure is still a probability. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid

variable {d : ℕ} {f : Pt d → ℝ}

theorem unit_measurable (d : ℕ) : MeasurableSet (unit d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem unit_volume (d : ℕ) : volume (unit d) = 1 := by
  simp [unit, Real.volume_pi_Ioo]

theorem unit_sub (d : ℕ) : unit d ⊆ Icc (0 : Pt d) 1 :=
  fun _ hx => ⟨fun j => (hx j (mem_univ j)).1.le, fun j => (hx j (mem_univ j)).2.le⟩

theorem unit_integrable (hf : Continuous f) : IntegrableOn f (unit d) :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set (unit_sub d)

theorem resample_continuous (hf : Continuous f) (k : Fin d) :
    Continuous (fun u => ∫ t in Ioo (0:ℝ) 1, f (update u k t)) := by
  have hc : Continuous (uncurry (fun u t => f (update u k t))) := hf.comp (continuous_update k)
  have h := continuous_parametric_integral_of_continuous (μ := volume.restrict (Ioo 0 1))
    hc (isCompact_Icc (a := (0:ℝ)) (b := 1))
  have he : (volume.restrict (Ioo (0:ℝ) 1)).restrict (Icc 0 1) = volume.restrict (Ioo 0 1) :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx => Ioo_subset_Icc_self hx)
  rwa [he] at h

theorem unit_split {f : Pt (d+1) → ℝ} (hf : Continuous f) (k : Fin (d+1)) :
    (∫ u in unit (d+1), f u) =
      ∫ y in unit d, ∫ t in Ioo (0:ℝ) 1, f (k.insertNth t y) := by
  have hprod (m : ℕ) : (volume : Measure (Pt m)).restrict (unit m) =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Ioo 0 1)) :=
    Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun _ => Ioo 0 1)
  have hmp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
    (fun _ => volume.restrict (Ioo 0 1)) k).symm _
  have hi := unit_integrable hf
  unfold IntegrableOn at hi
  rw [hprod] at hi
  rw [hprod, hprod]
  exact (hmp.integral_comp' f).symm.trans
    (integral_prod_symm _ (hmp.integrable_comp_of_integrable hi))

theorem resample (hf : Continuous f) (k : Fin d) :
    (∫ u in unit d, f u) = ∫ u in unit d, ∫ t in Ioo (0:ℝ) 1, f (update u k t) := by
  cases d with
  | zero => exact k.elim0
  | succ d =>
    rw [unit_split hf k, unit_split (resample_continuous hf k) k]
    apply setIntegral_congr_fun (unit_measurable d)
    intro y _
    simp only [Fin.update_insertNth, setIntegral_const, Real.volume_real_Ioo,
      sub_zero, max_eq_left zero_le_one, one_smul]

end JointEntropy.Grid

