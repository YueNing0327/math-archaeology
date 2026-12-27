import JointEntropy.Problem

/-! Product measures on the box and on its coordinate faces.
A face has a point mass at its fixed coordinate and ordinary interval
length at every other coordinate. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Teichmuller

variable {n : ℕ}

def side (l u : Point n) (i : Fin n) : Measure ℝ :=
  volume.restrict (Ioo (l i) (u i))

def boxFace (l u : Point n) (i : Fin n) (t : ℝ) : Measure (Point n) :=
  Measure.pi (Function.update (side l u) i (Measure.dirac t))

instance side_finite (l u : Point n) (i : Fin n) : IsFiniteMeasure (side l u i) :=
  ⟨by rw [side, Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

instance faceFactor_finite (l u : Point n) (i : Fin n) (t : ℝ) (j : Fin n) :
    IsFiniteMeasure (Function.update (side l u) i (Measure.dirac t) j) := by
  by_cases h : j = i
  · subst j; rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance

instance boxFace_finite (l u : Point n) (i : Fin n) (t : ℝ) :
    IsFiniteMeasure (boxFace l u i t) := by
  unfold boxFace
  infer_instance

theorem boxSet_eq_pi (l u : Point n) :
    boxSet l u = univ.pi (fun i => Ioo (l i) (u i)) := by
  ext x
  simp [boxSet, Set.mem_pi]

theorem boxSet_measurable (l u : Point n) : MeasurableSet (boxSet l u) := by
  rw [boxSet_eq_pi]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem boxSet_volume (l u : Point n) :
    volume (boxSet l u) = ∏ i, ENNReal.ofReal (u i - l i) := by
  rw [boxSet_eq_pi, Real.volume_pi_Ioo]

theorem boxSet_restrict (l u : Point n) :
    (volume : Measure (Point n)).restrict (boxSet l u) = Measure.pi (side l u) := by
  rw [boxSet_eq_pi]
  exact Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ))
    (fun i => Ioo (l i) (u i))

theorem boxFace_univ (l u : Point n) (i : Fin n) (t : ℝ) :
    boxFace l u i t univ = ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (u j - l j) := by
  rw [boxFace, Measure.pi_univ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self, measure_univ, one_mul]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, side, Measure.restrict_apply_univ,
    Real.volume_Ioo]

theorem boxFace_ae_eq (l u : Point n) (i : Fin n) (t : ℝ) :
    ∀ᵐ x ∂boxFace l u i t, x i = t := by
  have he : ∀ᵐ z ∂(Function.update (side l u) i (Measure.dirac t) i), z = t := by
    rw [Function.update_self]
    simp
  exact Measure.tendsto_eval_ae_ae.eventually he

theorem boxFace_mutuallySingular {l u : Point n} (i : Fin n) (h : l i < u i) :
    (boxFace l u i (l i)).MutuallySingular (boxFace l u i (u i)) := by
  refine ⟨{x : Point n | x i = u i}, measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const, ?_, ?_⟩
  · have hs : ∀ᵐ x ∂boxFace l u i (l i), x i ≠ u i :=
      (boxFace_ae_eq l u i (l i)).mono fun _ hx => hx ▸ h.ne
    simpa using ae_iff.mp hs
  · exact ae_iff.mp (boxFace_ae_eq l u i (u i))

theorem boxFace_ae_mem_Icc {l u : Point n} (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (l i) (u i)) :
    ∀ᵐ x ∂boxFace l u i t, x ∈ Icc l u := by
  have h (j : Fin n) : ∀ᵐ x ∂boxFace l u i t, x j ∈ Icc (l j) (u j) := by
    by_cases hj : j = i
    · subst j
      filter_upwards [boxFace_ae_eq l u i t] with x hx
      exact hx.symm ▸ ht
    · have hm : ∀ᵐ z ∂(Function.update (side l u) i (Measure.dirac t) j),
          z ∈ Icc (l j) (u j) := by
        rw [Function.update_of_ne hj, side]
        exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hz => Ioo_subset_Icc_self hz
      exact Measure.tendsto_eval_ae_ae.eventually hm
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact ⟨fun j => (hx j).1, fun j => (hx j).2⟩

end Teichmuller
