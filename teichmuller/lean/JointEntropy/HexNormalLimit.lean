import JointEntropy.HexNormalFee
import JointEntropy.HexGridDefs
import JointEntropy.GridInvoiceLimit

/-!
# Normal invoices for the 0.157 displacement

The bound is intrinsic to the tariff: the Lipschitz estimate gives a
factor of at most three times the weighted log price. In particular, empty
limiting fibers have zero total charge even when their log price diverges.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace JointEntropy.Grid.Six

variable {d : ℕ} {S : Set (Pt d)} {A : Set ℝ}

private lemma vertical_nonneg (hA : A ⊆ Ioo 0 1) : 0 ≤ Hex.verticalCost A := by
  have hl : volume.real A ≤ 1 := by
    simpa [Real.volume_real_Ioo] using measureReal_mono (μ := volume) hA measure_Ioo_lt_top.ne
  have hv := (Hex.height_bounds A).1
  rw [Hex.verticalCost_eq]
  exact sub_nonneg.mpr ((Real.log_nonpos measureReal_nonneg hl).trans
    (div_nonneg (mul_nonneg (by positivity) hv) measureReal_nonneg))

theorem unitCost_nonneg (hA : A ⊆ Ioo 0 1) : 0 ≤ unitCost A :=
  add_nonneg (vertical_nonneg hA) (sixNegative_nonneg _)

private lemma return_continuous : Continuous sixNegative :=
  continuous_iff_continuousAt.mpr fun x => (sixNegative_deriv x).continuousAt

private lemma return_upper {t : ℝ} (ht : 0 ≤ t) : sixNegative t ≤ 1.04715*t := by
  have hm : Monotone (fun y : ℝ => 1.04715*y-sixNegative y) := by
    have hd (y : ℝ) := ((hasDerivAt_id' y).const_mul 1.04715).fun_sub (sixNegative_deriv y)
    apply monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt)
    intro y
    rw [(hd y).deriv, mul_one]
    exact sub_nonneg.mpr (sixNegativeSlope_mem y).2
  have h := hm ht
  simp only [mul_zero, sixNegative_of_nonpos le_rfl, sub_zero] at h
  exact sub_nonneg.mp h

private lemma charge_dom (hs : A ⊆ Ioo 0 1) :
    |volume.real A * unitCost A| ≤
      3*(H (volume.real A) + Real.log 2 * volume.real A) := by
  have hu := vertical_nonneg hs
  have hle : unitCost A ≤ 3*Hex.verticalCost A := by
    unfold unitCost
    linarith only [return_upper hu, hu]
  have hc : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hhi := (Hex.height_bounds A).2
  have ha : volume.real A * Hex.verticalCost A ≤
      H (volume.real A) + Real.log 2 * volume.real A := by
    rw [Hex.verticalCost, Hex.corrected_section]
    exact add_le_add_right (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hhi) _
  rw [abs_of_nonneg (mul_nonneg measureReal_nonneg (unitCost_nonneg hs))]
  linarith only [ha, mul_le_mul_of_nonneg_left hle (measureReal_nonneg (μ := volume) (s := A))]

theorem charge_bound (hs : A ⊆ Ioo 0 1) :
    |volume.real A * unitCost A| ≤ 3 := by
  have hl : 0 ≤ volume.real A := measureReal_nonneg
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [charge_dom hs, H_le hl, mul_le_mul_of_nonneg_right hlog hl]

theorem charge_limit {A : ℕ → Set ℝ} {B : Set ℝ}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ Ioo 0 1)
    (hb : MeasurableSet B) (hbs : B ⊆ Ioo 0 1)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => volume.real (A n) * unitCost (A n)) atTop
      (𝓝 (volume.real B * unitCost B)) := by
  have hl := Comp.section_length_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hc
  by_cases h0 : volume.real B = 0
  · have ht := ((continuous_H.continuousAt.tendsto.comp hl).add
      (hl.const_mul (Real.log 2))).const_mul (3:ℝ)
    simp only [h0, H_zero, mul_zero, add_zero] at ht
    rw [h0, zero_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => mul_nonneg measureReal_nonneg (unitCost_nonneg (hs n)))
      (fun n => (le_abs_self _).trans (charge_dom (hs n)))
  have hu := vertical_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hbs hc h0
  exact hl.mul (hu.add (return_continuous.continuousAt.tendsto.comp hu))

theorem unitCost_measurable (hS : MeasurableSet S) (hsub : S ⊆ unit d) (k : Fin d) :
    Measurable (fun x => unitCost (fiber S k x)) := by
  have hg := invoice_fiber_graph hS k
  have hw := invoice_length_measurable hS k
  have he := row_height zero_le_one (invoice_fiber_sub hsub k) hg (by norm_num : (0:ℝ) ≤ 0.157)
  have hm : Measurable (fun x => height (0.157) (fiber S k x)) := by
    simp_rw [he]
    exact initialHeight_measurable (show 0 ≤ rate 0.157 by
      unfold rate; positivity)
      (rows_measurable hg) (fun _ => rowIndicator_mem _)
  have hv : Measurable (fun x => Hex.verticalCost (fiber S k x)) := by
    simp_rw [Hex.verticalCost_eq]
    exact ((measurable_const.mul hm).div hw).sub hw.log
  exact hv.add (return_continuous.measurable.comp hv)

theorem invoice_limit {A : ℕ → Set (Pt d)}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (hsub : S ⊆ unit d)
    (hc : ∀ᵐ x : Pt d, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) (k : Fin d) :
    Tendsto (fun n => invoice (A n) k) atTop (𝓝 (invoice S k)) := by
  unfold invoice
  apply tendsto_integral_of_dominated_convergence (fun _ => (3:ℝ))
  · intro n
    exact ((invoice_length_measurable (hm n) k).mul
      (unitCost_measurable (hm n) (hs n) k)).aestronglyMeasurable
  · exact integrableOn_const (by rw [unit_volume]; simp)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact charge_bound (invoice_fiber_sub (hs n) k x)
  · filter_upwards [ae_restrict_of_ae (ae_update hc k)] with x hx
    exact charge_limit (fun n => invoice_fiber_measurable (hm n) k x)
      (fun n => invoice_fiber_sub (hs n) k x) (invoice_fiber_measurable hS k x)
      (invoice_fiber_sub hsub k x) hx

end JointEntropy.Grid.Six
end
