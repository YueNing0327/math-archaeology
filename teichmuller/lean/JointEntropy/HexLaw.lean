import JointEntropy.Layer
import Mathlib.Analysis.Convex.Deriv

/-! A maximizing distorted probability for a finite-valued random height.
We build the measure in decreasing order of height. Each new level set
is rescaled as a whole, even when its points cannot be split. -/

open MeasureTheory Set
open scoped NNReal
namespace JointEntropy.Hex

variable {g : ℝ → ℝ}

/-- A concave distortion bounded above by its right endpoint is increasing. -/
private theorem distortion_mono (hc : ConcaveOn ℝ (Icc 0 1) g)
    (hu : ∀ x ∈ Icc (0:ℝ) 1, g x ≤ g 1) :
    MonotoneOn g (Icc 0 1) := by
  intro x hx y hy hxy
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  have hx1 := h.trans_le hy.2
  have he := hc.antitoneOn_slope_gt hx ⟨hy, h⟩ ⟨right_mem_Icc.mpr zero_le_one, hx1⟩ hy.2
  rw [slope_def_field, slope_def_field] at he
  have hn := (le_div_iff₀ (sub_pos.mpr h)).mp
    ((div_nonneg (sub_nonneg.mpr (hu x hx)) (sub_nonneg.mpr hx1.le)).trans he)
  rw [zero_mul] at hn
  exact sub_nonneg.mp hn

/-- A section contains mass x of the preceding levels (total y) and
mass z of the new level (total b). Both endpoints of its secant are
to the left of the corresponding endpoints of the full secant. -/
private theorem distortion_step (hc : ConcaveOn ℝ (Icc 0 1) g)
    {x y z b : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hz : 0 ≤ z) (hzb : z ≤ b)
    (hfull : y+b ≤ 1) :
    g x + ((g (y+b) - g y)/b) * z ≤ g (x+z) := by
  rcases hz.eq_or_lt with rfl | hz
  · simp
  have hb := hz.trans_le hzb
  have hsmall := add_le_add hxy hzb
  have hy := hx.trans hxy
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx, by linarith only [hsmall, hfull, hz]⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy, by linarith only [hb, hfull]⟩
  have hL : x+z ∈ Icc (0:ℝ) 1 := ⟨add_nonneg hx hz.le, hsmall.trans hfull⟩
  have hR : y+b ∈ Icc (0:ℝ) 1 := ⟨add_nonneg hy hb.le, hfull⟩
  have hyR : y < y+b := lt_add_of_pos_right _ hb
  have hxL : x < x+z := lt_add_of_pos_right _ hz
  have h₁ := hc.antitoneOn_slope_lt hR ⟨hx', hxy.trans_lt hyR⟩ ⟨hy', hyR⟩ hxy
  have h₂ := hc.antitoneOn_slope_gt hx' ⟨hL, hxL⟩ ⟨hR, hxy.trans_lt hyR⟩ hsmall
  rw [slope_comm g (y+b) y, slope_comm g (y+b) x] at h₁
  have h := h₁.trans h₂
  simp only [slope_def_field, add_sub_cancel_left] at h
  exact le_sub_iff_add_le'.mp ((le_div_iff₀ hz).mp h)

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {v : Y → ℝ}

/-- For a partial collection of values, both the domination and the
upper-level identities are relative to its preimage. -/
private theorem law_partial (hv : Measurable v) (hc : ConcaveOn ℝ (Icc 0 1) g)
    (hm : MonotoneOn g (Icc 0 1)) (hz : g 0 = 0) (L : Finset ℝ) :
    ∃ ξ : Measure Y, IsFiniteMeasure ξ ∧ ξ.real univ = g (ν.real {y | v y ∈ L}) ∧
      (∀ S : Set Y, MeasurableSet S → ξ.real S ≤ g (ν.real (S ∩ {y | v y ∈ L}))) ∧
      (∀ t : ℝ, level ξ v t = g (ν.real ({y | t < v y} ∩ {y | v y ∈ L}))) := by
  induction L using Finset.induction_on_min with
  | empty =>
    exact ⟨0, inferInstance, by simp [hz, level]⟩
  | insert a L ha ih =>
    obtain ⟨ξ,hξ,hall,hdom,hlev⟩ := ih
    let U := {y | v y ∈ L}
    let A := {y | v y = a}
    have hA : MeasurableSet A := hv (measurableSet_singleton a)
    have hd : Disjoint U A := disjoint_left.mpr fun y hy he => (ha _ hy).ne' he
    have he : {y | v y ∈ insert a L} = U ∪ A := by
      ext y
      simp only [mem_ofPred_eq, Finset.mem_insert, mem_union, U, A, or_comm]
    rw [he]
    have hmU : ν.real (U ∪ A) = ν.real U + ν.real A := measureReal_union hd hA
    have hfull : ν.real U + ν.real A ≤ 1 := hmU.ge.trans measureReal_le_one
    have hnonneg : 0 ≤ g (ν.real U + ν.real A) - g (ν.real U) :=
      sub_nonneg.mpr (hm ⟨measureReal_nonneg,measureReal_le_one⟩
        ⟨add_nonneg measureReal_nonneg measureReal_nonneg,hfull⟩ (le_add_of_nonneg_right measureReal_nonneg))
    let r : ℝ≥0 := ⟨(g (ν.real U + ν.real A) - g (ν.real U)) / ν.real A,
      div_nonneg hnonneg measureReal_nonneg⟩
    have hr : g (ν.real U) + (r:ℝ) * ν.real A = g (ν.real U + ν.real A) := by
      by_cases h : ν.real A = 0
      · simp [h]
      change g _ + (g (ν.real U + ν.real A) - g (ν.real U)) / ν.real A * ν.real A = _
      rw [div_mul_cancel₀ _ h, add_sub_cancel]
    let μ := ξ + r • ν.restrict A
    have hμ (S : Set Y) : μ.real S = ξ.real S + (r:ℝ) * ν.real (S ∩ A) := by
      unfold μ
      rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_restrict_apply' hA]
    refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
    · rw [hμ, univ_inter, hall, hmU]
      exact hr
    · intro S hS
      have hdis : Disjoint (S ∩ U) (S ∩ A) := hd.mono inter_subset_right inter_subset_right
      rw [hμ, inter_union_distrib_left, measureReal_union hdis (hS.inter hA)]
      exact (add_le_add (hdom S hS) le_rfl).trans (distortion_step hc measureReal_nonneg
        (measureReal_mono inter_subset_right) measureReal_nonneg (measureReal_mono inter_subset_right) hfull)
    · intro t
      unfold level at hlev ⊢
      rw [hμ, hlev]
      rcases lt_or_ge t a with ht | ht
      · have hu : U ⊆ {y | t < v y} := fun y hy => ht.trans (ha _ hy)
        have hx : A ⊆ {y | t < v y} := fun y hy => ht.trans_eq (Eq.symm hy)
        change g (ν.real ({y | t < v y} ∩ U)) + _ = _
        rw [inter_eq_self_of_subset_right hu, inter_eq_self_of_subset_right hx,
          inter_eq_self_of_subset_right (union_subset hu hx), hmU]
        exact hr
      · have hem : {y | t < v y} ∩ A = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun y hy => (not_lt.mpr ht) (lt_of_lt_of_eq hy.1 hy.2)
        rw [inter_union_distrib_left, hem, union_empty, measureReal_empty, mul_zero, add_zero]

/-- A probability dominated on every measurable set by u ↦ u + K u,
with equality on all strict upper levels of v. There is no atomlessness
or continuity hypothesis on the original law or on the kernel. -/
theorem exists_law (hv : Measurable v) (hf : (range v).Finite) {K : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Icc 0 1) K) (hz : K 0 = 0) (ho : K 1 = 0)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, K u ≤ 1-u) :
    ∃ ξ : Measure Y, IsProbabilityMeasure ξ ∧
      (∀ S : Set Y, MeasurableSet S → ξ.real S ≤ ν.real S + K (ν.real S)) ∧
      (∀ t : ℝ, level ξ v t = level ν v t + K (level ν v t)) := by
  let g := fun x => x + K x
  have hg : ConcaveOn ℝ (Icc 0 1) g := (concaveOn_id (convex_Icc _ _)).add hc
  have hg0 : g 0 = 0 := by simp [g, hz]
  have hg1 : g 1 = 1 := by simp [g, ho]
  have hm := distortion_mono hg (fun x hx => by rw [hg1]; exact le_sub_iff_add_le'.mp (hb x hx))
  obtain ⟨ξ,hξ,hall,hdom,hlev⟩ := law_partial ν hv hg hm hg0 hf.toFinset
  have hu : {y | v y ∈ hf.toFinset} = univ := by ext y; simp
  simp only [hu, inter_univ, probReal_univ (μ := ν), hg1] at hall hdom hlev
  refine ⟨ξ, ⟨?_⟩, hdom, hlev⟩
  rw [← ofReal_measureReal (μ := ξ) (s := univ), hall, ENNReal.ofReal_one]

end JointEntropy.Hex
