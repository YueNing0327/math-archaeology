import JointEntropy.HexZero
import JointEntropy.HexOriginal

open Set MeasureTheory
namespace JointEntropy.Hex
variable {p z b M R : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

private theorem good_base (A : Set ℝ) (hv : height 0.157 A = 0) :
    0 ≤ 1-volume.real A*(1+verticalCost A+positivePrice 2.0472 (verticalCost A)) := by
  by_cases hl : volume.real A = 0
  · simp [hl]
  have he : volume.real A * Real.exp (verticalCost A) = 1 := by
    rw [verticalCost_eq,hv,mul_zero,zero_div,zero_sub,Real.exp_neg,
      Real.exp_log (lt_of_le_of_ne measureReal_nonneg (Ne.symm hl)), mul_inv_cancel₀ hl]
  have h := mul_le_mul_of_nonneg_left (positivePrice_le_exp
    (by norm_num : (1:ℝ) ≤ 2.0472) (verticalCost A))
    (measureReal_nonneg (μ := volume) (s := A))
  linarith only [h,he]

theorem settlement (hlen : volume U = 1)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hp : 1 < p) (hz : 0 < z) (he : Grid.Six.badWidth U I = b) :
    let v := fun y => height 0.157 (I y)
    let l := fun y => volume.real (I y)
    let ξ := fun y => verticalCost (I y)
    let orig := fun y => 1-l y*(1+ξ y+positivePrice 2.0472 (ξ y))+Cb b*v y
    let share := fun y => if 0 < v y then allow p z b (ξ y) (l y) (v y) else 0
    let gap := fun y => 2.0472*(l y-v y)*prefixGap (l y) (v y)
    (∫ y in U, share y)+(∫ y in U, gap y) ≤
      g p z*(∫ y in U, orig y)+S p z/H₁ p z*(∫ y in U, v y)+D p z/H₁ p z*b^2 := by
  intro v l ξ orig share gap
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ,hlen]⟩
  have hu : volume U ≠ ⊤ := by simp [hlen]
  let E := {y | 0 < v y}
  let ν := volume.restrict U
  obtain ⟨hm,hv,_⟩ := original_row_data hR hs hI he
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  have ho : Integrable orig ν := Pairing.finite_labels hu hI hf (fun A =>
    1-volume.real A*(1+verticalCost A+positivePrice 2.0472 (verticalCost A))+Cb b*height 0.157 A)
  have ha : Integrable share ν := Pairing.finite_labels hu hI hf (fun A =>
    if 0 < height 0.157 A then allow p z b (verticalCost A) (volume.real A) (height 0.157 A) else 0)
  have hd : Integrable gap ν := Pairing.finite_labels hu hI hf (fun A =>
    2.0472*(volume.real A-height 0.157 A)*prefixGap (volume.real A) (height 0.157 A))
  have hi : Integrable (E.indicator (fun _ => D p z/H₁ p z*b)) ν :=
    (integrableOn_const hu).integrable.indicator hE
  have hl := ho.const_mul (g p z)
  have hr := hv.const_mul (S p z/H₁ p z)
  have hm' : ∀ y, share y + gap y ≤ g p z*orig y+S p z/H₁ p z*v y+
      E.indicator (fun _ => D p z/H₁ p z*b) y := by
    intro y
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy,show share y = allow p z b (ξ y) (l y) (v y) from ite_eq_left hy]
      unfold allow gap orig
      exact le_of_eq (by ring)
    · have hz' : v y = 0 := le_antisymm (not_lt.mp hy) (height_bounds _).1
      rw [indicator_of_notMem hy,show share y = 0 from ite_eq_right hy]
      simp only [orig,gap,hz',prefixGap,zero_div,sub_zero,Real.log_one,mul_zero,add_zero]
      exact mul_nonneg (g_nonneg hp hz) (good_base (I y) hz')
  have ht := integral_mono (ha.fun_add hd) ((hl.fun_add hr).fun_add hi) hm'
  rw [integral_add ha hd,integral_add (hl.fun_add hr) hi,integral_add hl hr,
    integral_indicator hE,setIntegral_const,smul_eq_mul,
    show ν.real E = b from he,integral_const_mul,integral_const_mul] at ht
  exact ht.trans_eq (by ring)

end JointEntropy.Hex
