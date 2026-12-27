import JointEntropy.CompApproxBottom
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Approximate a measurable family by finite lists of distinct rows.
The approximation is in measure on the joint space, then eventually
pointwise outside a null set. The same sequence works after compression. -/
namespace JointEntropy.Comp
open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal symmDiff

private def fibres (E : Set (ℝ × ℝ)) (y : ℝ) := {x | (y,x) ∈ E}

private def rowRing : Set (Set (ℝ × ℝ)) :=
  {E | MeasurableSet E ∧ (range (fibres E)).Finite}

private theorem rowRing_isRing : IsSetRing rowRing where
  empty_mem := ⟨MeasurableSet.empty, finite_range_const (c := (∅ : Set ℝ))⟩
  union_mem := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    refine ⟨hs.union ht, (hs'.image2 (· ∪ ·) ht').subset ?_⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨_, mem_range_self y, _, mem_range_self y, rfl⟩
  sdiff_mem := by
    rintro s t ⟨hs, hs'⟩ ⟨ht, ht'⟩
    refine ⟨hs.diff ht, (hs'.image2 (· \ ·) ht').subset ?_⟩
    rintro _ ⟨y, rfl⟩
    exact ⟨_, mem_range_self y, _, mem_range_self y, rfl⟩

private theorem rowRing_generates :
    (inferInstance : MeasurableSpace (ℝ × ℝ)) = generateFrom rowRing := by
  refine le_antisymm ?_ (generateFrom_le fun _ h => h.1)
  refine (generateFrom_prod (α := ℝ) (β := ℝ)).ge.trans (generateFrom_mono ?_)
  rintro _ ⟨s, hs, t, ht, rfl⟩
  refine ⟨MeasurableSet.prod hs ht, (finite_singleton t |>.insert ∅).subset ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases h : y ∈ s
  · have he : fibres (s ×ˢ t) y = t := by ext x; simp [fibres, h]
    exact Or.inr he
  · have he : fibres (s ×ˢ t) y = ∅ := by ext x; simp [fibres, h]
    exact Or.inl he

/-- Summable symmetric-difference errors give eventual equality, rather
than merely convergence in measure. -/
private theorem finite_fibres_ae {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∃ T : ℕ → Set (ℝ × ℝ), (∀ n, T n ∈ rowRing) ∧
      ∀ᵐ z ∂μ, ∀ᶠ n in atTop, (z ∈ T n ↔ z ∈ E) := by
  have htop : (univ : Set (ℝ × ℝ)) ∈ rowRing :=
    ⟨MeasurableSet.univ, finite_range_const (c := (univ : Set ℝ))⟩
  have happrox (n : ℕ) : ∃ T ∈ rowRing, μ (T ∆ E) < (2:ℝ≥0∞)⁻¹ ^ n :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing rowRing_isRing
      ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr htop, by simp⟩
      rowRing_generates hE (pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num))))
  choose T hT ht using happrox
  have hsum : ∑' n, μ (T n ∆ E) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num)
      (tsum_le_tsum fun n => (ht n).le)
  refine ⟨T, hT, ?_⟩
  filter_upwards [ae_eventually_notMem (s := fun n => T n ∆ E) hsum] with z hz
  filter_upwards [hz] with n hn
  exact ⟨fun h => by_contra fun h' => hn (Or.inl ⟨h, h'⟩),
    fun h => by_contra fun h' => hn (Or.inr ⟨h, h'⟩)⟩

/-- Approximation by a finite palette of rows. We do not require the
rows themselves, or the row base U, to be finite unions of intervals. -/
theorem approx_rows {I : ℝ → Set ℝ} {U : Set ℝ} {R : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]
    (hU : MeasurableSet U) (_hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) :
    ∃ J : ℕ → ℝ → Set ℝ, (∀ n, MeasurableSet {z : ℝ × ℝ | z.2 ∈ J n z.1}) ∧
      (∀ n y, J n y ⊆ Ioo 0 R) ∧ (∀ n, (range (J n)).Finite) ∧
      (∀ᵐ x : ℝ, ∀ᵐ y : ℝ, ∀ᶠ n in atTop,
        (y ∈ transverse U (J n) x ↔ y ∈ transverse U I x)) ∧
      (∀ᵐ x : ℝ, ∀ᵐ y : ℝ, ∀ᶠ n in atTop,
        (y ∈ transverse U (bottomRows (J n)) x ↔ y ∈ transverse U (bottomRows I) x)) := by
  let μ := ((volume : Measure ℝ).restrict U).prod (volume.restrict (Ioo 0 R))
  obtain ⟨T, hT, ha⟩ := finite_fibres_ae (μ := μ) hI
  let J := fun n y => fibres (T n) y ∩ Ioo 0 R
  have hm (n : ℕ) : MeasurableSet {z : ℝ × ℝ | z.2 ∈ J n z.1} :=
    (hT n).1.inter (measurable_snd measurableSet_Ioo)
  have hb (n : ℕ) (y : ℝ) : J n y ⊆ Ioo 0 R := inter_subset_right
  have hfin (n : ℕ) : (range (J n)).Finite := by
    refine ((hT n).2.image (fun A => A ∩ Ioo 0 R)).subset ?_
    rintro _ ⟨y, rfl⟩
    exact ⟨_, mem_range_self y, rfl⟩
  unfold μ at ha
  rw [Measure.prod_restrict, ae_restrict_iff' (hU.prod measurableSet_Ioo)] at ha
  have ha' : ∀ᵐ z ∂((volume : Measure ℝ).prod volume), z.1 ∈ U →
      ∀ᶠ n in atTop, (z.2 ∈ J n z.1 ↔ z.2 ∈ I z.1) := by
    filter_upwards [ha] with z hz
    intro hy
    by_cases hx : z.2 ∈ Ioo 0 R
    · filter_upwards [hz ⟨hy, hx⟩] with n hn
      exact ⟨fun h => hn.mp h.1, fun h => ⟨hn.mpr h, hx⟩⟩
    · exact .of_forall fun n => iff_of_false (mt (fun h => hb n _ h) hx)
        (mt (fun h => hs _ h) hx)
  refine ⟨J, hm, hb, hfin, ?_, approx_bottom hU hs hI hm hb ha'⟩
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha'
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with x hx
  filter_upwards [hx] with y hy
  by_cases h : y ∈ U
  · filter_upwards [hy h] with n hn
    exact and_congr_right fun _ => hn
  · exact .of_forall fun _ => by simp [transverse, h]

end JointEntropy.Comp

