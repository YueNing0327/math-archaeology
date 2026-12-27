import JointEntropy.SiteLocalDefs
import JointEntropy.GridInvoiceLimit

/-! Stability of the original angular account. We integrate the
unscaled tail of the actual fibre. A null fibre requires neither a
conditional probability nor a convention for a quotient of lengths. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology
namespace JointEntropy.Grid.Site
open JointEntropy.Cross
variable {p : ℝ} {d : ℕ}

private def entry (p : ℝ) (I : Set ℝ) :=
  Iᶜ.indicator (fun w => ω p (tailLen I w))

private theorem entry_eq {I : Set ℝ} (hI : MeasurableSet I) (p : ℝ) :
    angle p I = ∫ w in Ioo (0:ℝ) 1, entry p I w :=
  (setIntegral_indicator hI.compl).symm

private theorem omega_cont (hp : 1 < p) : Continuous (ω p) :=
  continuous_const.mul (continuous_const.sub ((continuous_const.sub continuous_id').rpow_const
    (fun _ => Or.inr (zero_lt_one.trans hp).le)))

private theorem entry_bound (hp : 1 < p) (I : Set ℝ) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1) :
    ‖entry p I w‖ ≤ 1 := by
  have ht : tailLen I w ∈ Icc (0:ℝ) 1 := by
    refine ⟨measureReal_nonneg, ?_⟩
    have hsub : I ∩ Ioo w 1 ⊆ Ioo 0 1 :=
      inter_subset_right.trans (Ioo_subset_Ioo_left hw.1.le)
    exact (measureReal_mono hsub measure_Ioo_lt_top.ne).trans_eq
      (by rw [Real.volume_real_Ioo_of_le zero_le_one, sub_zero])
  by_cases hy : w ∈ Iᶜ
  · rw [entry, indicator_of_mem hy]
    have hp₀ := zero_lt_one.trans hp
    have h₁ := sub_nonneg.mpr ((div_le_one hp₀).mpr hp.le)
    have hv := sub_nonneg.mpr ht.2
    have h₂ := sub_nonneg.mpr (Real.rpow_le_one hv (sub_le_self _ ht.1) hp₀.le)
    rw [ω, Real.norm_of_nonneg (mul_nonneg h₁ h₂)]
    exact (mul_le_of_le_one_right h₁ (sub_le_self _ (Real.rpow_nonneg hv p))).trans
      (sub_le_self _ (by positivity))
  rw [entry, indicator_of_notMem hy, norm_zero]
  exact zero_le_one

theorem angle_bound (hp : 1 < p) {I : Set ℝ} (hI : MeasurableSet I) :
    ‖angle p I‖ ≤ 1 := by
  rw [entry_eq hI]
  exact (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
    (fun _ hw => entry_bound hp I hw)).trans_eq
      (by rw [Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_mul])

private theorem measurable_entry {Y : Type*} [MeasurableSpace Y] {I : Y → Set ℝ}
    (hp : 1 < p) (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    Measurable (uncurry fun x => entry p (I x)) := by
  have hT : MeasurableSet {z : (Y × ℝ) × ℝ | z.2 ∈ I z.1.1 ∩ Ioo z.1.2 1} :=
    ((measurable_fst.fst.prodMk measurable_snd) hI).inter
      ((measurableSet_lt measurable_fst.snd measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have ht : Measurable (fun z : Y × ℝ => tailLen (I z.1) z.2) :=
    (measurable_measure_prodMk_left (ν := volume) hT).ennreal_toReal
  classical
  convert ((omega_cont hp).measurable.comp ht).indicator hI.compl using 1
  funext z
  simp only [uncurry, entry, indicator_apply, mem_compl_iff, mem_ofPred_eq, comp_apply]

theorem angle_measurable {Y : Type*} [MeasurableSpace Y] {I : Y → Set ℝ}
    (hp : 1 < p) (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1}) :
    Measurable (fun x => angle p (I x)) := by
  have hi (x : Y) : MeasurableSet (I x) := measurable_prodMk_left hI
  simp_rw [entry_eq (hi _)]
  exact (measurable_entry hp hI).stronglyMeasurable.integral_prod_right.measurable

/-- Every fixed tail is a finite-window section. This convergence
holds at all thresholds, not just away from the line's endpoints. -/
private theorem tail_limit {A : ℕ → Set ℝ} {I : Set ℝ}
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ Ioo 0 1)
    (hI : MeasurableSet I)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ I) (w : ℝ) :
    Tendsto (fun n => tailLen (A n) w) atTop (𝓝 (tailLen I w)) := by
  apply Comp.section_length_limit (U := Ioo 0 1) measurableSet_Ioo measure_Ioo_lt_top.ne
    (fun n => (hm n).inter measurableSet_Ioo) (fun n => inter_subset_left.trans (hs n))
    (hI.inter measurableSet_Ioo)
  filter_upwards [hc] with y hy
  filter_upwards [hy] with n hn
  exact and_congr_left' hn

theorem angle_limit {A : ℕ → Set ℝ} {I : Set ℝ} (hp : 1 < p)
    (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ Ioo 0 1)
    (hI : MeasurableSet I)
    (hc : ∀ᵐ y : ℝ, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ I) :
    Tendsto (fun n => angle p (A n)) atTop (𝓝 (angle p I)) := by
  simp_rw [entry_eq (hm _), entry_eq hI]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
    (integrableOn_const measure_Ioo_lt_top.ne) ?_ ?_
  · intro n
    have ht : Antitone (tailLen (A n)) := by
      intro x y hxy
      refine measureReal_mono (inter_subset_inter (Subset.rfl) (Ioo_subset_Ioo_left hxy)) ?_
      exact measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne
    exact (((omega_cont hp).measurable.comp ht.measurable).indicator
      (hm n).compl).aestronglyMeasurable
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact entry_bound hp (A n) hw
  · filter_upwards [ae_restrict_of_ae hc] with w hw
    by_cases hi : w ∈ I
    · rw [entry, indicator_of_notMem (notMem_compl_iff.mpr hi)]
      apply tendsto_const_nhds.congr'
      filter_upwards [hw] with n hn
      rw [entry, indicator_of_notMem (notMem_compl_iff.mpr (hn.mpr hi))]
    rw [entry, indicator_of_mem (mem_compl hi)]
    apply ((omega_cont hp).continuousAt.tendsto.comp (tail_limit hm hs hI hc w)).congr'
    filter_upwards [hw] with n hn
    rw [entry, indicator_of_mem (mem_compl (mt hn.mp hi))]
    rfl

theorem account_limit {d : ℕ} {S : Set (Pt d)} {A : ℕ → Set (Pt d)} {p : ℝ}
    (hp : 1 < p) (hm : ∀ n, MeasurableSet (A n)) (hs : ∀ n, A n ⊆ unit d)
    (hS : MeasurableSet S) (_h : S ⊆ unit d)
    (hc : ∀ᵐ y : Pt d ∂volume, ∀ᶠ n in atTop, y ∈ A n ↔ y ∈ S) (k : Fin d) :
    Tendsto (fun n => account p (A n) k) atTop (𝓝 (account p S k)) := by
  unfold account
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) ?_
    (integrableOn_const (by rw [unit_volume]; simp)) ?_ ?_
  · exact fun n => (angle_measurable hp (invoice_fiber_graph (hm n) k)).aestronglyMeasurable
  · intro n
    filter_upwards with x
    exact angle_bound hp (invoice_fiber_measurable (hm n) k x)
  · filter_upwards [ae_restrict_of_ae (ae_update hc k)] with x hx
    exact angle_limit hp (fun n => invoice_fiber_measurable (hm n) k x)
      (fun n => invoice_fiber_sub (hs n) k x) (invoice_fiber_measurable hS k x) hx

end JointEntropy.Grid.Site
