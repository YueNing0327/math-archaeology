import JointEntropy.GridInvoiceDefs

/-! Splitting off a physical coordinate of an integrable cube function.
In contrast to the continuous version, this applies to section invoices. -/
open MeasureTheory Set
namespace JointEntropy.Grid

private theorem cube_restrict_pi (m : ℕ) : (volume : Measure (Pt m)).restrict (unit m) =
    Measure.pi (fun _ => (volume : Measure ℝ).restrict (Ioo 0 1)) :=
  Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) (fun _ => Ioo 0 1)

theorem unit_integrable_iff {d : ℕ} (k : Fin (d+1)) (f : Pt (d+1) → ℝ) :
    IntegrableOn f (unit (d+1)) ↔
    Integrable (fun z : ℝ × Pt d => f (k.insertNth z.1 z.2))
      ((volume.restrict (Ioo 0 1)).prod (volume.restrict (unit d))) := by
  unfold IntegrableOn
  rw [cube_restrict_pi, cube_restrict_pi]
  have hmp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
    (fun _ => volume.restrict (Ioo 0 1)) k).symm _
  exact (hmp.integrable_comp_emb (g := f) (MeasurableEquiv.measurableEmbedding _)).symm

theorem unit_split_integrable {d : ℕ} {f : Pt (d+1) → ℝ}
    (hf : IntegrableOn f (unit (d+1))) (k : Fin (d+1)) :
    (∫ u in unit (d+1), f u) =
      ∫ y in unit d, ∫ t in Ioo (0:ℝ) 1, f (k.insertNth t y) := by
  have hi := (unit_integrable_iff k f).mp hf
  refine Eq.trans ?_ (integral_prod_symm _ hi)
  rw [cube_restrict_pi, cube_restrict_pi]
  have hmp := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ)
    (fun _ => volume.restrict (Ioo 0 1)) k).symm _
  exact (hmp.integral_comp' f).symm

end JointEntropy.Grid
