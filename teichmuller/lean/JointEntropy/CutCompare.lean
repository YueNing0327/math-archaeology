import JointEntropy.FeeDefs
import JointEntropy.FirstHeight

/-!
The comparison column in limit-closure/alternate.md §2.2 is a prefix up
to an endpoint. The comparison does not require a minimizing prefix.
-/
noncomputable section
open MeasureTheory Set
namespace JointEntropy

/-- Test the displacement infimum against any set equal a.e. to a prefix. -/
theorem prefix_pair_le (A : Set ℝ) {B : Set ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hB : B =ᵐ[volume] Ioo 0 t) : fee A ≤ pairFee A B := by
  have hA : A =ᵐ[volume] A := Filter.Eventually.of_forall fun _ => Iff.rfl
  have he : pairFee A B = pairFee A (Ioo 0 t) := by
    unfold pairFee
    rw [measureReal_congr (hA.diff hB), measureReal_congr (hB.diff hA)]
  have hc := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlo : BddBelow (range fun r : Ici (0:ℝ) => pairFee A (Ioo 0 r.val)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r, rfl⟩
    exact add_nonneg (mul_nonneg hc.le measureReal_nonneg)
      (mul_nonneg (by norm_num) measureReal_nonneg)
  rw [he, fee, height, mul_div_cancel₀ _ (by positivity : 2 * Real.log 2 ≠ 0)]
  exact ciInf_le hlo ⟨t, ht⟩

/-- Downward closure relative to the positive half-line determines a
bounded set up to an endpoint. The empty set has endpoint zero. -/
theorem downward_prefix {B : Set ℝ} {S : ℝ} (hS : 0 ≤ S) (hs : B ⊆ Ioo 0 S)
    (hdown : ∀ y ∈ B, ∀ z, 0 < z → z ≤ y → z ∈ B) :
    ∃ t ∈ Icc (0:ℝ) S, B =ᵐ[volume] Ioo 0 t := by
  rcases B.eq_empty_or_nonempty with he | hn
  · exact ⟨0, ⟨le_rfl, hS⟩, by simp [he]⟩
  have hu : ∀ y ∈ B, y ≤ S := fun _ hy => (hs hy).2.le
  have hb : BddAbove B := ⟨S, hu⟩
  obtain ⟨u, hu'⟩ := hn
  refine ⟨sSup B, ⟨(hs hu').1.le.trans (le_csSup hb hu'), csSup_le ⟨u, hu'⟩ hu⟩, ?_⟩
  filter_upwards [volume.ae_ne (sSup B)] with y hy
  constructor
  · intro h
    exact ⟨(hs h).1, lt_of_le_of_ne (le_csSup hb h) hy⟩
  · intro h
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup (show B.Nonempty from ⟨u, hu'⟩) h.2
    exact hdown z hz y h.1 hyz.le

/-- The compressed comparison rows are nested for positive row indices.
A zero or out-of-range index has an empty cut row. -/
theorem cut_prefix {R S : ℝ} {s : ℝ → ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hs : ∀ x, s x ∈ Icc (0:ℝ) S) (hm : Measurable s) (x : ℝ) :
    ∃ t ∈ Icc (0:ℝ) S,
      slice (firstRows (cutFamily R s)) x =ᵐ[volume] Ioo 0 t := by
  have hb (y : ℝ) : cutFamily R s y ⊆ Ioo 0 R := fun _ hw => hw.1
  have hmeas (y : ℝ) : MeasurableSet (cutFamily R s y) := by
    by_cases hy : 0 < y
    · simp only [cutFamily, mem_Ioo, hy, true_and]
      exact measurableSet_Ioo.inter (measurableSet_lt measurable_const hm)
    · simp [cutFamily, mem_Ioo, hy]
  apply downward_prefix hS
  · intro y hy
    by_contra hn
    have he : cutFamily R s y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro w hw
      exact hn ⟨hw.2.1, hw.2.2.trans_le (hs w).2⟩
    change x ∈ Ioo 0 (firstHeight (cutFamily R s y)) at hy
    simp [he] at hy
  · intro y hy z hz hzy
    have hincl : cutFamily R s y ⊆ cutFamily R s z :=
      fun _ hw => ⟨hw.1, hz, lt_of_le_of_lt hzy hw.2.2⟩
    have h := firstHeight_sub hR (hb y) (hb z) (hmeas y) (hmeas z)
    rw [sdiff_eq_empty.mpr hincl, measureReal_empty, mul_zero] at h
    exact ⟨hy.1, hy.2.trans_le (sub_nonpos.mp h)⟩

/-- The original diagram hypotheses are retained for the integration
interface. Only the comparison family needs structure at this step. -/
theorem cut_compare {I : ℝ → Set ℝ} {R S : ℝ} {s : ℝ → ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hs : ∀ x, s x ∈ Icc (0:ℝ) S)
    (hm : Measurable s) (_hi : ∀ y, I y ⊆ Ioo 0 R)
    (_hg : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (x : ℝ) :
    fee (slice (firstRows I) x) ≤
      pairFee (slice (firstRows I) x) (slice (firstRows (cutFamily R s)) x) := by
  obtain ⟨t, ht, he⟩ := cut_prefix hR hS hs hm x
  exact prefix_pair_le _ ht.1 he

end JointEntropy
