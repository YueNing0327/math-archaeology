import JointEntropy.AdaptiveDefs
import JointEntropy.KernelTax
import JointEntropy.KernelTail

/-! On each physical line the cumulative width lies in [0,1] and
increases with the height. The full unit-width tail is an integrable
majorant independent of the scale selected later. -/

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.Adaptive

variable {d m : ℕ} {p Z : ℝ}

theorem width_measurable (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) : Measurable (width E v k x) := by
  suffices Monotone (width E v k x) from this.measurable
  intro a b hab
  have hsub : line (pool E v a) k x ⊆ line (pool E v b) k x :=
    fun _ h => ⟨h.1,h.2.trans hab⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _)

theorem shade_eval_measurable {X : Type*} [MeasurableSpace X] {f g : X → ℝ}
    (hf : Measurable f) (hg : Measurable g) (p : ℝ) :
    Measurable (fun a => shade p (f a) (g a)) :=
  measurable_const.sub ((measurable_const.add (hf.mul (hg.pow_const p))).pow_const (-gamma p))

private theorem shade_majorant (hp : 1 < p) (hZ : 0 ≤ Z) {t r : ℝ}
    (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ r * shade p Z (r/t) ∧ r * shade p Z (r/t) ≤ shade p Z (1/t) := by
  have hr' := div_nonneg hr.1 ht.le
  have hq := shade_nonneg hp hZ hr'
  refine ⟨mul_nonneg hr.1 hq, (mul_le_of_le_one_left hq hr.2).trans ?_⟩
  exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hZ (Real.rpow_nonneg hr' p)))
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr' (div_le_div_of_nonneg_right hr.2 ht.le) (zero_lt_one.trans hp).le)
        hZ) 1)
    (neg_nonpos.mpr (gamma_pos hp).le)) 1

theorem income_integrable (hp : 1 < p) (hZ : 0 ≤ Z) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) :
    IntegrableOn (fun t => width E v k x t * shade p Z (width E v k x t/t)) (Ioi (0:ℝ)) := by
  have hm := width_measurable E v k x
  have hs := shade_eval_measurable (measurable_const (a := Z)) (hm.div measurable_id) p
  refine (shade_tail hp hZ le_rfl).1.mono' (hm.mul hs).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hb := shade_majorant hp hZ (mem_Ioi.mp ht) (frac_mem (line (pool E v t) k x))
  rw [Real.norm_eq_abs, width, abs_of_nonneg hb.1]
  exact hb.2

theorem income_nonneg (hp : 1 < p) (hZ : 0 ≤ Z) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) : 0 ≤ income p Z E v k x :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    (shade_majorant hp hZ (mem_Ioi.mp ht) (frac_mem (line (pool E v t) k x))).1

theorem income_le (hp : 1 < p) (hZ : 0 ≤ Z) (E : Set (Cell d m)) (v : Cell d m → ℝ)
    (k : Fin d) (x : Cell d m) : income p Z E v k x ≤ Z^(1/p) := by
  obtain ⟨hi,he⟩ := shade_tail hp hZ le_rfl
  rw [Real.zero_rpow (zero_lt_one.trans hp).ne', zero_add, sub_zero] at he
  refine (setIntegral_mono_on (income_integrable hp hZ E v k x) hi measurableSet_Ioi ?_).trans_eq he
  exact fun t ht => (shade_majorant hp hZ (mem_Ioi.mp ht) (frac_mem (line (pool E v t) k x))).2

end JointEntropy.Grid.Adaptive
