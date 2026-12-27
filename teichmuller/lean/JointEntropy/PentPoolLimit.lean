import JointEntropy.PentProjectionMeas
import JointEntropy.SiteNormal

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace JointEntropy.Grid.PentProjection
variable {p : ℝ} {d : ℕ}

def account (p : ℝ) (S : Set (Pt d)) (k : Fin d) :=
  ∫ x in unit d, angle p (fiber S k x)

def inner (p : ℝ) (I : Set ℝ) (w : ℝ) :=
  ∫ s in Ioo (0:ℝ) 1, cost s I w * density p s

theorem inner_meas (p : ℝ) {I : Set ℝ} (hI : MeasurableSet I) : Measurable (inner p I) := by
  refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right ?_)
  refine Measurable.stronglyMeasurable (Measurable.mul
    (cost_measurable (I := fun _ : ℝ × ℝ => I) measurable_snd measurable_fst
      (measurable_snd hI)) ?_)
  change Measurable (fun a : ℝ × ℝ => density p a.2)
  unfold density
  fun_prop

theorem norm_price (hp : 1 < p) {I : Set ℝ} (hI : MeasurableSet I) (w : ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) :
    ‖cost s I w * density p s‖ ≤ min s 1 * density p s := by
  have h : 0 ≤ cost s I w := le_min hs.1.le (setIntegral_nonneg (hI.inter measurableSet_Ioo)
    fun _ hy => le_min zero_le_one (div_nonneg hs.1.le (sub_nonneg.mpr hy.2.2.le)))
  rw [Real.norm_of_nonneg (mul_nonneg h (density_nonneg hp hs)),min_eq_left hs.2.le]
  exact mul_le_mul_of_nonneg_right (min_le_left _ _) (density_nonneg hp hs)

theorem inner_bound (hp : 1 < p) {I : Set ℝ} (hI : MeasurableSet I) (w : ℝ) :
    ‖inner p I w‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le (integrable_cap hp 1).integrable
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun _ hs => norm_price hp hI w hs))
  rw [integral_cap hp (right_mem_Icc.mpr zero_le_one),Cross.ω,sub_self,
    Real.zero_rpow (by linarith : p ≠ 0),sub_zero,mul_one] at h
  exact h.trans (sub_le_self _ (div_nonneg zero_le_one (by linarith)))

private def entry (p : ℝ) (I : Set ℝ) := Iᶜ.indicator (inner p I)
private theorem entry_eq {I : Set ℝ} (hI : MeasurableSet I) (p : ℝ) :
    angle p I = ∫ w in Ioo (0:ℝ) 1, entry p I w :=
  (setIntegral_indicator hI.compl).symm

private theorem inner_limit {A : ℕ → Set ℝ} {I : Set ℝ} (hp : 1 < p)
    (hm : ∀ n, MeasurableSet (A n)) (hI : MeasurableSet I)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ I) (w : ℝ) :
    Tendsto (fun n => inner p (A n) w) atTop (𝓝 (inner p I w)) := by
  refine tendsto_integral_of_dominated_convergence _ ?_ (integrable_cap hp 1).integrable ?_ ?_
  · intro n
    refine Measurable.aestronglyMeasurable (Measurable.mul
      (cost_measurable (I := fun _ : ℝ => A n) measurable_id measurable_const
        (measurable_snd (hm n))) ?_)
    change Measurable (density p)
    unfold density; fun_prop
  · exact fun n => ae_restrict_of_forall_mem measurableSet_Ioo fun _ hs => norm_price hp (hm n) w hs
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  apply Tendsto.mul_const
  apply tendsto_const_nhds.min
  have he (B : Set ℝ) (hb : MeasurableSet B) :
      (∫ y in B ∩ Ioo w 1, min 1 (s/(1-y))) =
        ∫ y in Ioo w 1, B.indicator (fun z => min 1 (s/(1-z))) y := by
    rw [setIntegral_indicator hb,inter_comm]
  simp_rw [he _ (hm _),he _ hI]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
    (integrableOn_const measure_Ioo_lt_top.ne) ?_ ?_
  · exact fun n => Measurable.aestronglyMeasurable (Measurable.indicator (by fun_prop) (hm n))
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    by_cases h : y ∈ A n
    · rw [indicator_of_mem h,Real.norm_of_nonneg (le_min zero_le_one
        (div_nonneg hs.1.le (sub_nonneg.mpr hy.2.le)))]
      exact min_le_left _ _
    simp [h]
  filter_upwards [ae_restrict_of_ae hc] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [hy] with n hn
  by_cases hyi : y ∈ I
  · rw [indicator_of_mem hyi,indicator_of_mem (hn.mpr hyi)]
  · rw [indicator_of_notMem hyi,indicator_of_notMem (mt hn.mp hyi)]

theorem angle_limit {A : ℕ → Set ℝ} {I : Set ℝ} (hp : 1 < p)
    (hm : ∀ n, MeasurableSet (A n)) (_hs : ∀ n, A n ⊆ Ioo 0 1)
    (hI : MeasurableSet I)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ I) :
    Tendsto (fun n => angle p (A n)) atTop (𝓝 (angle p I)) := by
  simp_rw [entry_eq (hm _), entry_eq hI]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
    (integrableOn_const measure_Ioo_lt_top.ne) ?_ ?_
  · intro n
    exact ((inner_meas p (hm n)).indicator (hm n).compl).aestronglyMeasurable
  · intro n
    filter_upwards with w
    by_cases he : w ∈ (A n)ᶜ
    · rw [entry,indicator_of_mem he]; exact inner_bound hp (hm n) w
    simp [entry,he]
  · filter_upwards [ae_restrict_of_ae hc] with w hw
    by_cases hi : w ∈ I
    · rw [entry, indicator_of_notMem (notMem_compl_iff.mpr hi)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with n hn
      rw [entry, indicator_of_notMem (notMem_compl_iff.mpr (hn.mpr hi))]
    rw [entry, indicator_of_mem (mem_compl hi)]
    apply (inner_limit hp hm hI hc w).congr'
    filter_upwards [hw] with n hn
    rw [entry, indicator_of_mem (mem_compl (mt hn.mp hi))]

theorem account_limit {d : ℕ} {S : Set (Pt d)} {A : ℕ → Set (Pt d)} {p : ℝ}
    (hp : 1 < p) (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (_h : S ⊆ unit d)
    (hc : ∀ᵐ y : Pt d ∂volume, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ S) (k : Fin d) :
    Tendsto (fun n => account p (A n) k) atTop (𝓝 (account p S k)) := by
  unfold account
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
    (integrableOn_const (by rw [unit_volume]; simp)) ?_ ?_
  · exact fun n => (angle_measurable p (invoice_fiber_graph (hm n) k)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    rw [Real.norm_of_nonneg (angle_nonneg hp (invoice_fiber_measurable (hm n) k x))]
    exact (angle_le hp (invoice_fiber_measurable (hm n) k x)).trans ((le_abs_self _).trans (Site.angle_bound hp (invoice_fiber_measurable (hm n) k x)))
  · filter_upwards [ae_restrict_of_ae (ae_update hc k)] with x hx
    exact angle_limit hp (fun n => invoice_fiber_measurable (hm n) k x)
      (fun n => invoice_fiber_sub (hs n) k x) (invoice_fiber_measurable hS k x) hx

end JointEntropy.Grid.PentProjection
