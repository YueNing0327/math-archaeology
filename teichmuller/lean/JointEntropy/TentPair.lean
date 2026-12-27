import JointEntropy.FirstDefs
import JointEntropy.Quantile

/-! limit-closure/alternate.md §2.2 (8): the first height layer tested
against a single tent. The upper and lower laws may share an atom at a tie. -/

open MeasureTheory Set Function
namespace JointEntropy

private theorem tent_cross {a b t : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    t*(1-t)*(a*(1-b)) ≤ tent t (t*a + (1-t)*b) := by
  have h := sub_nonneg.mpr ht.2.le
  rw [tent, le_sub_iff_add_le, le_min_iff]
  constructor
  · have hb' := mul_le_of_le_one_right h hb.2
    linarith only [mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ha.2))
      (sub_nonneg.mpr (hb'.trans (sub_le_self _ ht.1.le)))]
  · linarith only [mul_nonneg (mul_nonneg h hb.1) (add_nonneg h (mul_nonneg ht.1.le ha.1))]

variable {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {δ α β : Measure Y} {f : Y → ℝ} {t : ℝ}

/-- Undo a mixture, including integrability of both conditional means. -/
private theorem split_mean (ht : t ∈ Ioo (0:ℝ) 1)
    (hd : δ = ENNReal.ofReal t • α + ENNReal.ofReal (1-t) • β)
    (hi : Integrable f δ) :
    Integrable f α ∧ Integrable f β ∧
    (∫ y, f y ∂δ) = t * (∫ y, f y ∂α) + (1-t) * (∫ y, f y ∂β) := by
  rw [hd] at hi ⊢
  have h := sub_pos.mpr ht.2
  have hl := hi.left_of_add_measure
  have hr := hi.right_of_add_measure
  refine ⟨(integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr ht.1)
      ENNReal.ofReal_ne_top).mp hl,
    (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr h)
      ENNReal.ofReal_ne_top).mp hr, ?_⟩
  rw [integral_add_measure hl hr, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ht.1.le, ENNReal.toReal_ofReal h.le, smul_eq_mul, smul_eq_mul]

variable [IsProbabilityMeasure δ] {μ : Measure X} [IsFiniteMeasure μ]
    {g : Y → X → ℝ} {K L : ℝ}

/-- Both terms of the second comparison in (8), with arbitrary nonnegative
weights. Complementing a column reverses its directed gap. -/
theorem tent_pair_both
    (hm : Measurable f) (hi : Integrable f δ) (h0 : ∀ y, 0 ≤ f y)
    (hg : Measurable (uncurry g)) (hg01 : ∀ y x, g y x = 0 ∨ g y x = 1)
    (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hgeo : ∀ y z, f y - f z ≤ ∫ x, diffCost K L (g y x) (g z x) ∂μ)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ r in Ioi (0:ℝ), tent t (level δ f r)) ≤
      K*(∫ x, tent t (occ δ g x) ∂μ) + L*(∫ x, tent t (1-occ δ g x) ∂μ) := by
  obtain ⟨α, β, hprobα, hprobβ, hd, hmin⟩ := top_split δ hm ht
  obtain ⟨hα, hβ, hmean⟩ := split_mean ht hd hi
  have hgI := fun y x => binary_mem (hg01 y x)
  have hprod (ν : Measure Y) [IsProbabilityMeasure ν] : Integrable (uncurry g) (ν.prod μ) :=
    binary_integrable hg (fun p => hg01 p.1 p.2)
  have hcost := overlap_pair (hprod α) (hprod β) hgI hgI hα hβ
    (.of_forall fun y => .of_forall (hgeo y))
  have hleft : (∫ r in Ioi (0:ℝ), tent t (level δ f r)) =
      t*(1-t)*((∫ y, f y ∂α) - ∫ y, f y ∂β) := by
    simp_rw [tent, ← hmin]
    rw [integral_sub ((level_integrable hm hα h0).const_mul t)
      ((level_integrable hm hi h0).const_mul t), integral_const_mul, integral_const_mul]
    have h₁ : (∫ r in Ioi (0:ℝ), level α f r) = ∫ y, f y ∂α :=
      (hα.integral_eq_integral_meas_lt (.of_forall h0)).symm
    have h₂ : (∫ r in Ioi (0:ℝ), level δ f r) = ∫ y, f y ∂δ :=
      (hi.integral_eq_integral_meas_lt (.of_forall h0)).symm
    rw [h₁, h₂, hmean]
    ring
  rw [hleft]
  refine (mul_le_mul_of_nonneg_left hcost (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))).trans ?_
  have hiδ := occ_integrable (hprod δ)
  have hit : Integrable (fun x => tent t (occ δ g x)) μ :=
    ((integrable_const t).inf hiδ).sub (hiδ.const_mul t)
  have hcomp : Integrable (fun x => 1-occ δ g x) μ := (integrable_const (1:ℝ)).sub hiδ
  have hit' : Integrable (fun x => tent t (1-occ δ g x)) μ :=
    ((integrable_const t).inf hcomp).sub (hcomp.const_mul t)
  have hc := diffCost_integrable (a := K) (d := L)
    (occ_integrable (hprod α)) (occ_integrable (hprod β)) (occ_mem_all hgI) (occ_mem_all hgI)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hit.const_mul K) (hit'.const_mul L)]
  refine integral_mono (hc.const_mul _) ((hit.const_mul K).add (hit'.const_mul L)) fun x => ?_
  have hmix : occ δ g x = t*occ α g x + (1-t)*occ β g x :=
    (split_mean (f := fun y => g y x) ht hd
      (binary_integrable (hg.comp measurable_prodMk_right) (fun y => hg01 y x))).2.2
  change t*(1-t)*diffCost K L (occ α g x) (occ β g x) ≤
    K*tent t (occ δ g x) + L*tent t (1-occ δ g x)
  have hαx := occ_mem_all (ν := α) hgI x
  have hβx := occ_mem_all (ν := β) hgI x
  have hco {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 1-u ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  rw [hmix, show 1-(t*occ α g x+(1-t)*occ β g x) =
      t*(1-occ α g x)+(1-t)*(1-occ β g x) by ring]
  unfold diffCost
  linarith only [mul_le_mul_of_nonneg_left (tent_cross hαx hβx ht) hk,
    mul_le_mul_of_nonneg_left (tent_cross (hco hαx) (hco hβx) ht) hl]

/-- A directed row comparison controls every tent integral of the layer lengths. -/
theorem tent_pair
    (hm : Measurable f) (hi : Integrable f δ) (h0 : ∀ y, 0 ≤ f y)
    (hg : Measurable (uncurry g)) (hg01 : ∀ y x, g y x = 0 ∨ g y x = 1)
    (hk : 0 ≤ K)
    (hgeo : ∀ y z, f y - f z ≤ ∫ x, diffCost K 0 (g y x) (g z x) ∂μ)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ r in Ioi (0:ℝ), tent t (level δ f r)) ≤ K*(∫ x, tent t (occ δ g x) ∂μ) := by
  simpa only [zero_mul, add_zero] using
    tent_pair_both hm hi h0 hg hg01 hk le_rfl hgeo ht

end JointEntropy

