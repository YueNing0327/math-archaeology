import JointEntropy.FaceDefs
import JointEntropy.FaceFormula
import JointEntropy.FaceAffine

/-! The normalized objective on positive box half-widths. The same
reference face serves for both sides, with opposite orientations. -/
noncomputable section
open MeasureTheory Set
namespace Teichmuller

variable {n : ℕ} {a : Table n} {p : ℝ} {s l u : Point n}

def boxObjective (a : Table n) (p : ℝ) (s : Point n) :=
  ∑ i, faceAvg (-1) 1 i 1 (fun x => weight a p i (fun j => s j*x j)) / s i

theorem boxObjective_continuous (a : Table n) (hp : 1 ≤ p) :
    ContinuousOn (boxObjective a p) {s | ∀ i, 0 < s i} := by
  unfold boxObjective
  refine continuousOn_finsetSum _ fun i _ => ?_
  have ht : (1:ℝ) ∈ Icc ((-1 : Point n) i) ((1 : Point n) i) := by
    change (1:ℝ) ∈ Icc (-1) 1
    norm_num
  have he := Measure.restrict_eq_self_of_ae_mem (boxFace_ae_mem_Icc i ht)
  let f : Point n → Point n → ℝ := fun s x => weight a p i (fun j => s j*x j)
  have hf : Continuous (Function.uncurry f) :=
    (weight_continuous a hp i).comp
      (show Continuous (fun z : Point n × Point n => fun j => z.1 j * z.2 j) by fun_prop)
  have hi := continuous_parametric_integral_of_continuous (μ := boxFace (-1) 1 i 1)
    hf (isCompact_Icc (a := (-1:Point n)) (b := 1))
  rw [he] at hi
  exact (hi.div_const _).continuousOn.div (continuous_apply i).continuousOn
    (fun _ hs => (hs i).ne')

theorem boxObjective_smul (ha : 0 ≤ a) (hp : 1 ≤ p) (s : Point n) {c : ℝ} (hc : 0 < c) :
    boxObjective a p (c • s) = boxObjective a p s := by
  unfold boxObjective
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (x : Point n) : weight a p i (fun j => (c • s) j * x j) =
      c * weight a p i (fun j => s j * x j) := by
    rw [show (fun j => (c • s) j * x j) = c • (fun j => s j * x j) from by
      ext j; simp [mul_assoc], weight_smul ha hp, abs_of_pos hc]
  unfold faceAvg
  simp_rw [he]
  rw [integral_const_mul, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    mul_div_mul_left _ _ hc.ne']

/-- Pair corresponding points on the two opposite faces. The displacements
from the center are d and -d, so their difference cancels any translation. -/
private theorem pair_weight (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) (m d : Point n) :
    2 * weight a p i d ≤ weight a p i (m - d) + weight a p i (m + d) := by
  have h := weight_add_le ha hp i ((-1 : ℝ) • (m - d)) (m + d)
  have he : (-1 : ℝ) • (m - d) + (m + d) = (2:ℝ) • d := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [he, weight_smul ha hp, weight_smul ha hp, abs_neg, abs_one, one_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact h

private theorem pair_face (ha : 0 ≤ a) (hp : 1 ≤ p) (i : Fin n) (m s : Point n) :
    2 * faceAvg (-1) 1 i 1 (fun x => weight a p i (fun j => s j*x j)) ≤
      faceAvg (-1) 1 i 1 (fun x => weight a p i (fun j => m j - s j*x j)) +
      faceAvg (-1) 1 i 1 (fun x => weight a p i (fun j => m j + s j*x j)) := by
  have ht : (1:ℝ) ∈ Icc ((-1 : Point n) i) ((1 : Point n) i) := by
    change (1:ℝ) ∈ Icc (-1) 1
    norm_num
  let d : Point n → Point n := fun x j => s j*x j
  have hd : Continuous d := by unfold d; fun_prop
  have hi₀ : Integrable (fun x => weight a p i (d x)) (boxFace (-1) 1 i 1) :=
    boxFace_continuous_integrable ((weight_continuous a hp i).comp hd) i ht
  have hi₁ : Integrable (fun x => weight a p i (m - d x)) (boxFace (-1) 1 i 1) :=
    boxFace_continuous_integrable ((weight_continuous a hp i).comp (continuous_const.sub hd)) i ht
  have hi₂ : Integrable (fun x => weight a p i (m + d x)) (boxFace (-1) 1 i 1) :=
    boxFace_continuous_integrable ((weight_continuous a hp i).comp (continuous_const.add hd)) i ht
  have h : (∫ x, 2 * weight a p i (d x) ∂boxFace (-1) 1 i 1) ≤
      ∫ x, weight a p i (m - d x) + weight a p i (m + d x) ∂boxFace (-1) 1 i 1 :=
    integral_mono (hi₀.const_mul _) (hi₁.add hi₂) (fun x => pair_weight ha hp i m (d x))
  rw [integral_const_mul, integral_add hi₁ hi₂] at h
  unfold faceAvg
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h measureReal_nonneg

/-- Centered boxes have exactly the normalized objective value. -/
theorem boxObjective_centered (ha : 0 ≤ a) (hp : 1 ≤ p) (hs : ∀ i, 0 < s i) :
    boxObjective a p s = ∑ i, rowCharge a p (-s) s i := by
  have h : ∀ i, (-s) i < s i := fun i => neg_lt_self (hs i)
  unfold boxObjective
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ht, hb⟩ := faceAvg_affine h i (weight_continuous a hp i)
  have hzero (j : Fin n) : (s j + (-s) j)/2 = 0 := by simp
  have hside (j : Fin n) : (s j - (-s) j)/2 = s j := by rw [Pi.neg_apply]; ring
  have he (x : Point n) : weight a p i (fun j => -(s j*x j)) =
      weight a p i (fun j => s j*x j) := by
    simpa using! weight_smul ha hp i (-1) (fun j => s j*x j)
  simp only [hzero, hside, zero_add, zero_sub, he] at ht hb
  rw [rowCharge, ht, hb, Pi.neg_apply]
  have hi := hs i
  field_simp
  ring

/-- No translate beats the centered box of the same side lengths. -/
theorem boxObjective_le (ha : 0 ≤ a) (hp : 1 ≤ p) (h : ∀ i, l i < u i) :
    boxObjective a p (fun i => (u i-l i)/2) ≤ ∑ i, rowCharge a p l u i := by
  unfold boxObjective
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨ht, hb⟩ := faceAvg_affine h i (weight_continuous a hp i)
  rw [rowCharge, ht, hb, div_div_eq_mul_div, mul_comm _ (2:ℝ)]
  exact div_le_div_of_nonneg_right
    (pair_face ha hp i (fun j => (u j+l j)/2) (fun j => (u j-l j)/2)) (sub_nonneg.mpr (h i).le)

end Teichmuller

