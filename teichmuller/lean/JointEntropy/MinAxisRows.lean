import JointEntropy.MinAxisLine
import JointEntropy.MinAxisAid
import JointEntropy.MinAxisDebit
import JointEntropy.MinAxisSwap
import JointEntropy.MinAxisSectorRefund

/-! A physical cross-section at a fixed positive x. Integrate each
bad-line estimate on its actual z-tile before summing. The visible
width after Fubini accounts for precisely the minimum-coordinate sector. -/

open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open Quart Site JointEntropy.Cross

variable {m : ℕ} {x p : ℝ}

private theorem tile_id (hx : 0 < x) (i : Fin m) :
    IntegrableOn (fun z : ℝ => z) (tile x i) := by
  refine (continuous_id'.integrableOn_Icc (a := 0) (b := x⁻¹)).mono_set ?_
  intro z hz
  exact ⟨(tile_sub hx i hz).le, ((div_lt_one (inv_pos.mpr hx)).mp (segment_sub i hz).2).le⟩

private theorem tile_row (hx : 0 < x) (hp : p ∈ Ioc (1:ℝ) P) (I : Rows m)
    (i : Fin m) (hi : i ∈ poor I) :
    (1/(m:ℝ))*scaled p (I i) x + deposit x i ≤
      x^2*(∫ z in tile x i, z + aid (nlen x (poor I)) z) +
      x^2*(∫ y in Ioi (0:ℝ), visible x i y * credit x I i y) := by
  have hsub : tile x i ⊆ stretch x (poor I) :=
    fun _ hz => mem_stretch.mpr ⟨i,hi,hz⟩
  have hf := stretch_finite hx (poor I)
  have ht := measure_ne_top_of_subset hsub hf
  have hA := aid_int (stretch_meas x (poor I)) (stretch_sub hx (poor I)) hf
  rw [stretch_volume hx] at hA
  have hsum := (tile_id hx i).add (hA.mono_set hsub)
  have hes : IntegrableOn escrow (tile x i) := by
    have he : escrow = (Ici 1).indicator (fun z => z-0.71) := by
      ext z
      simp only [escrow, indicator_apply, mem_Ici]
    rw [he]
    exact ((tile_id hx i).integrable.sub (integrableOn_const ht).integrable).indicator
      measurableSet_Ici
  have hc : IntegrableOn (fun _ => angle p (stretch x (I i))) (tile x i) :=
    integrableOn_const ht
  obtain ⟨hpaid,heq⟩ := swap (credit_int hx I i) hx i
  have h := setIntegral_mono_on (hc.add hes) (hsum.add hpaid) (tile_meas x i)
    (fun z hz => line_cap hx (tile_sub hx i hz) hp I i hi)
  rw [integral_add' hc.integrable hes.integrable, integral_add' hsum.integrable hpaid.integrable,
    setIntegral_const, smul_eq_mul, tile_volume hx, heq] at h
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg x)
  rw [mul_add, mul_add, deposit_scale hx] at h'
  have he : x^2*(wid m x*angle p (stretch x (I i))) = (1/(m:ℝ))*scaled p (I i) x := by
    unfold scaled stretch wid
    field_simp
  rwa [he] at h'

/-- Only bad labels can charge a wall or receive a credit. The
quadratic part of the wall budget is used once, via fund. -/
theorem rows [NeZero m] (hx : 0 < x) (hp : p ∈ Ioc (1:ℝ) P) (I : Rows m) :
    (1/(m:ℝ))*angles p x I + reserved x I ≤ B (poor I) 1 +
      x^2*(∑ i : Fin m, ∫ y in Ioi (0:ℝ), visible x i y * credit x I i y) := by
  let income (i : Fin m) := ∫ y in Ioi (0:ℝ), visible x i y * credit x I i y
  have hzero (i : Fin m) (_ : i ∈ Finset.univ) (hi : i ∉ (poor I).toFinset) : ¬bad (I i) :=
    fun h => hi (mem_toFinset.mpr h)
  have hangle : (∑ i ∈ (poor I).toFinset, scaled p (I i) x) = angles p x I :=
    Finset.sum_subset (Finset.subset_univ _) (fun i hi h => good_angle hp.1 hx (hzero i hi h))
  have hcredit : (∑ i ∈ (poor I).toFinset, income i) = ∑ i, income i := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro i hi h
    simp [income, credit, hzero i hi h]
  have h := Finset.sum_le_sum (s := (poor I).toFinset)
    (fun i hi => tile_row hx hp I i (mem_toFinset.mp hi))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hangle] at h
  have hf := (le_div_iff₀' (sq_pos_of_pos hx)).mp (fund hx (poor I))
  exact h.trans (add_le_add hf (le_of_eq (congrArg (x^2 * ·) hcredit)))

end JointEntropy.Grid.MinAxis
