import JointEntropy.KernelAverage
import JointEntropy.KernelGraph
import JointEntropy.KernelBase
import JointEntropy.KernelLevel

/-! The projection inequality (9) of paths.md §4 for the actual
piecewise constant heights required on an equal grid. Every term here
is in cell-average units (multiply both sides by m⁻ᵈ for volume).
The support E is allowed to contain rows of zero height. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid
variable {d m : ℕ} {p t : ℝ} {c : Pt d}

def layerCredit (p : ℝ) (c : Pt d) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (t : ℝ) :=
  (∑ x, baseTax p c k (frac (line E k x)) t) -
    gamma p*qHat p c k * (∑ x, frac (line (onTop E v t) k x)) -
    qHat p c k * (∑ x, levelBill p E v k x t)

variable [NeZero m]

theorem layer_credit_bound (hp : 1 < p) (hc : 0 ≤ c) (ht : 0 < t)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) :
    (∑ k, layerCredit p c E v k t) ≤
      weightSum (fun x => avg x (layerLoss p c t)) (pool E v t) := by
  refine le_trans ?_ (kernel_layer hp hc ht (pool E v t))
  refine Finset.sum_le_sum fun k _ => ?_
  rw [layerCredit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have he := width_split E v k x t
  have hle := sub_nonneg.mp ((frac_mem _).1.trans he.ge)
  have h := tax_layer hp hc k (frac_mem _).1 hle ht
  rw [he] at h
  exact h

theorem layer_credit_integral (hp : 1 < p) (hc : 0 ≤ c)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) (k : Fin d) :
    IntegrableOn (layerCredit p c E v k) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), layerCredit p c E v k t) =
      qMean p c k * projMass E k - gamma p*qHat p c k * blockVolume E v -
        qHat p c k * (∑ x, gridT2 p E v k x) := by
  have hi (x : Cell d m) (_ : x ∈ Finset.univ) :=
    (base_tax hp hc k (frac_mem (line E k x)).1).1
  obtain ⟨hw,hw'⟩ := level_width E v hv k
  have hl (x : Cell d m) (_ : x ∈ Finset.univ) := level_bill_integrable hp E v k x
  have h₁ := integrable_finsetSum _ hi
  have h₂ := hw.integrable.const_mul (gamma p*qHat p c k)
  have h₃ := (integrable_finsetSum _ hl).const_mul (qHat p c k)
  refine ⟨(h₁.sub h₂).sub h₃, ?_⟩
  unfold layerCredit
  erw [integral_sub (h₁.sub h₂) h₃, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul, integral_finsetSum _ hi, integral_finsetSum _ hl, hw']
  rw [projMass]
  simp_rw [(base_tax hp hc k (frac_mem _).1).2, gridT2, Finset.mul_sum]

/-- Every finite dimension, arbitrary grid via its exact cell integrals.
No assumption of normal feasibility, no monotonicity of E or v. -/
theorem second_projection (hp : 1 < p) (hc : 0 ≤ c)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (hv : ∀ x, 0 ≤ v x) :
    gMean p c * blockVolume E v +
      (∑ k, (qMean p c k * projMass E k - qHat p c k * ∑ x, gridT2 p E v k x)) ≤
      graphPay p c E v := by
  have h (k : Fin d) (_ : k ∈ Finset.univ) := (layer_credit_integral hp hc E v hv k).1
  obtain ⟨hi,he⟩ := graph_layers hp hc E v hv
  have he' := integral_mono_ae (integrable_finsetSum _ h) hi
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => layer_credit_bound hp hc ht E v)
  rw [he, integral_finsetSum _ h] at he'
  simp_rw [(layer_credit_integral hp hc E v hv _).2, Finset.sum_sub_distrib] at he'
  rw [← Finset.sum_mul, ← loss_avg hp hc, loss_mean hp hc] at he'
  rw [Finset.sum_sub_distrib]
  linarith only [he']

omit [NeZero m] in
theorem constant_T2 (p : ℝ) (E : Set (Cell d m)) (k : Fin d) (x : Cell d m) (a : ℝ) :
    gridT2 p E (fun _ => a) k x = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t _
  unfold levelBill
  dsimp only
  by_cases h : t < a
  · rw [show onTop E (fun _ => a) t = E by ext; simp [onTop,h]]
    by_cases hzero : frac (line E k x) = 0
    · rw [hzero, zero_mul]
    · simp [div_self hzero,kernel]
  · rw [show onTop E (fun _ => a) t = ∅ by ext; simp [onTop,h]]
    simp [line, frac, kernel]

theorem pure_projection (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m)) :
    gMean p c * (E.ncard:ℝ) + ∑ k, qMean p c k * projMass E k ≤
      graphPay p c E (fun _ => 1) := by
  have h := second_projection hp hc E (fun _ => 1) (fun _ => zero_le_one)
  rw [Set.ncard_eq_toFinset_card E]
  simpa only [constant_T2, Finset.sum_const_zero, mul_zero, sub_zero,
    blockVolume, weightSum_eq, Finset.sum_const, nsmul_eq_mul,
    mul_one, Set.Finite.toFinset_eq_toFinset] using h

end JointEntropy.Grid

