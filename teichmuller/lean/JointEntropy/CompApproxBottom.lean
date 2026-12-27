import JointEntropy.CompDefs

/-! A bounded row approximation passes to its bottom compression. The
possible failure of indicator convergence at each moving endpoint lies
on a single measurable graph, so it disappears after swapping axes. -/
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Comp

/-- Convergence of lengths along each row where the approximation holds. -/
theorem approx_row_length {I : Set ℝ} {J : ℕ → Set ℝ} {R : ℝ}
    (hs : I ⊆ Ioo 0 R) (hI : MeasurableSet I)
    (hJ : ∀ n, MeasurableSet (J n)) (hb : ∀ n, J n ⊆ Ioo 0 R)
    (ha : ∀ᵐ x : ℝ, ∀ᶠ n in atTop, (x ∈ J n ↔ x ∈ I)) :
    Tendsto (fun n => volume.real (J n)) atTop (𝓝 (volume.real I)) := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 R)
  have heq (A : Set ℝ) (hA : MeasurableSet A) (hsub : A ⊆ Ioo 0 R) :
      volume.real A = ∫ x, A.indicator (1 : ℝ → ℝ) x ∂μ := by
    rw [integral_indicator_one hA, measureReal_restrict_apply hA,
      inter_eq_self_of_subset_left hsub]
  simp_rw [heq I hI hs, fun n => heq (J n) (hJ n) (hb n)]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (measurable_one.indicator (hJ n)).aestronglyMeasurable
  · exact integrableOn_const measure_Ioo_lt_top.ne
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ J n <;> simp [hx]
  · filter_upwards [ae_restrict_of_ae ha] with x hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hx] with n hn
    by_cases h : x ∈ I <;> simp [hn, h]

theorem approx_bottom {I : ℝ → Set ℝ} {J : ℕ → ℝ → Set ℝ} {U : Set ℝ} {R : ℝ}
    (hU : MeasurableSet U) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hJ : ∀ n, MeasurableSet {z : ℝ × ℝ | z.2 ∈ J n z.1})
    (hb : ∀ n y, J n y ⊆ Ioo 0 R)
    (ha : ∀ᵐ z ∂((volume : Measure ℝ).prod volume), z.1 ∈ U →
      ∀ᶠ n in atTop, (z.2 ∈ J n z.1 ↔ z.2 ∈ I z.1)) :
    ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, ∀ᶠ n in atTop,
      (y ∈ transverse U (bottomRows (J n)) x ↔ y ∈ transverse U (bottomRows I) x) := by
  have hlen : Measurable (fun y => volume.real (I y)) :=
    (measurable_measure_prodMk_left (ν := volume) hI).ennreal_toReal
  have hgraph : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, x ≠ U.indicator (fun y => volume.real (I y)) y := by
    apply (Measure.ae_ae_comm
      (p := fun y x : ℝ => x ≠ U.indicator (fun y => volume.real (I y)) y)
      (measurableSet_eq_fun measurable_snd ((hlen.indicator hU).comp measurable_fst)).compl).mp
    filter_upwards with y
    simp [ae_iff]
  filter_upwards [hgraph] with x hx
  filter_upwards [hx, Measure.ae_ae_of_ae_prod ha] with y hxy hy
  by_cases hyU : y ∈ U
  · rw [indicator_of_mem hyU] at hxy
    have ht := approx_row_length (I := I y) (J := fun n => J n y) (hs y)
      (measurable_prodMk_left hI) (fun n => measurable_prodMk_left (hJ n))
      (fun n => hb n y) (hy.mono fun _ h => h hyU)
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · filter_upwards [ht.eventually_const_lt hlt] with n hn
      simp [transverse, bottomRows, hlt, hn]
    · filter_upwards [ht.eventually_lt_const hgt] with n hn
      simp [transverse, bottomRows, not_lt.mpr hgt.le, not_lt.mpr hn.le]
  · exact .of_forall fun _ => by simp [transverse, hyU]

end JointEntropy.Comp

