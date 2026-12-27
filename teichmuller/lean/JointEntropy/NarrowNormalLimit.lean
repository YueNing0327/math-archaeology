import JointEntropy.NarrowNormalFee
import JointEntropy.LowPrice
import JointEntropy.GridInvoiceLimit

/-!
# Normal invoices for the 1/6 displacement

The bound is intrinsic to the tariff: the Lipschitz estimate gives a
factor of at most two times the weighted log price. In particular, empty
limiting fibers have zero total charge even when their log price diverges.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace JointEntropy.Grid.Narrow
open JointEntropy.Low (Tariff)

variable {d : ℕ} {S : Set (Pt d)} {A : Set ℝ}

private lemma vertical_nonneg (hA : A ⊆ Ioo 0 1) : 0 ≤ verticalCost A := by
  have hl : volume.real A ≤ 1 := by
    simpa [Real.volume_real_Ioo] using measureReal_mono (μ := volume) hA measure_Ioo_lt_top.ne
  have hv := (height_at_bounds (d := 1/6) (by norm_num) A).1
  rw [verticalCost_eq]
  exact sub_nonneg.mpr ((Real.log_nonpos measureReal_nonneg hl).trans
    (div_nonneg (mul_nonneg (by positivity) hv) measureReal_nonneg))

theorem unitCost_nonneg (P : Tariff) (hA : A ⊆ Ioo 0 1) : 0 ≤ unitCost P A :=
  add_nonneg (vertical_nonneg hA) (Low.B_nonneg P _)

private lemma charge_dom (P : Tariff) (hs : A ⊆ Ioo 0 1) :
    |volume.real A * unitCost P A| ≤
      2*(H (volume.real A) + Real.log 2 * volume.real A) := by
  have hu := vertical_nonneg hs
  have hlin := Low.B_slope P hu
  rw [P.zero le_rfl, sub_zero, sub_zero] at hlin
  have hle : unitCost P A ≤ 2*verticalCost A := by
    unfold unitCost
    linarith only [hlin, mul_le_mul_of_nonneg_right P.upper hu]
  have hc : 0 < 2 * Real.log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hhi := (height_at_bounds (d := 1/6) (by norm_num) A).2
  have ha : volume.real A * verticalCost A ≤
      H (volume.real A) + Real.log 2 * volume.real A := by
    rw [verticalCost, corrected_section]
    exact add_le_add_right (by rw [mul_comm]; exact (le_div_iff₀ hc).mp hhi) _
  rw [abs_of_nonneg (mul_nonneg measureReal_nonneg (unitCost_nonneg P hs))]
  linarith only [ha, mul_le_mul_of_nonneg_left hle (measureReal_nonneg (μ := volume) (s := A))]

theorem charge_bound (P : Tariff) (hs : A ⊆ Ioo 0 1) :
    |volume.real A * unitCost P A| ≤ 2 := by
  have hl : 0 ≤ volume.real A := measureReal_nonneg
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [charge_dom P hs, H_le hl, mul_le_mul_of_nonneg_right hlog hl]

theorem charge_limit (P : Tariff) {A : ℕ → Set ℝ} {B : Set ℝ}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ Ioo 0 1)
    (hb : MeasurableSet B) (hbs : B ⊆ Ioo 0 1)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ B) :
    Tendsto (fun n => volume.real (A n) * unitCost P (A n)) atTop
      (𝓝 (volume.real B * unitCost P B)) := by
  have hl := Comp.section_length_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hc
  by_cases h0 : volume.real B = 0
  · have ht := ((continuous_H.continuousAt.tendsto.comp hl).add
      (hl.const_mul (Real.log 2))).const_mul (2:ℝ)
    simp only [h0, H_zero, mul_zero, add_zero] at ht
    rw [h0, zero_mul]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => mul_nonneg measureReal_nonneg (unitCost_nonneg P (hs n)))
      (fun n => (le_abs_self _).trans (charge_dom P (hs n)))
  have hu := vertical_limit measurableSet_Ioo measure_Ioo_lt_top.ne hm hs hb hbs hc h0
  exact hl.mul (hu.add ((Low.B_continuous P).continuousAt.tendsto.comp hu))

theorem unitCost_measurable (P : Tariff) (hS : MeasurableSet S) (hsub : S ⊆ unit d) (k : Fin d) :
    Measurable (fun x => unitCost P (fiber S k x)) := by
  have hg := invoice_fiber_graph hS k
  have hw := invoice_length_measurable hS k
  have he := row_height zero_le_one (invoice_fiber_sub hsub k) hg (by norm_num : (0:ℝ) ≤ 1/6)
  have hm : Measurable (fun x => height (1/6) (fiber S k x)) := by
    simp_rw [he]
    exact initialHeight_measurable (rate_bounds (d := 1/6) (by norm_num)).1
      (rows_measurable hg) (fun _ => rowIndicator_mem _)
  have hv : Measurable (fun x => verticalCost (fiber S k x)) := by
    simp_rw [verticalCost_eq]
    exact ((measurable_const.mul hm).div hw).sub hw.log
  exact hv.add ((Low.B_continuous P).measurable.comp hv)

theorem invoice_limit (P : Tariff) {A : ℕ → Set (Pt d)}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (hsub : S ⊆ unit d)
    (hc : ∀ᵐ x : Pt d, ∀ᶠ n in atTop, x ∈ A n ↔ x ∈ S) (k : Fin d) :
    Tendsto (fun n => invoice P (A n) k) atTop (𝓝 (invoice P S k)) := by
  unfold invoice
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
  · intro n
    exact ((invoice_length_measurable (hm n) k).mul
      (unitCost_measurable P (hm n) (hs n) k)).aestronglyMeasurable
  · exact integrableOn_const (by rw [unit_volume]; simp)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact charge_bound P (invoice_fiber_sub (hs n) k x)
  · filter_upwards [ae_restrict_of_ae (ae_update hc k)] with x hx
    exact charge_limit P (fun n => invoice_fiber_measurable (hm n) k x)
      (fun n => invoice_fiber_sub (hs n) k x) (invoice_fiber_measurable hS k x)
      (invoice_fiber_sub hsub k x) hx

end JointEntropy.Grid.Narrow
end
