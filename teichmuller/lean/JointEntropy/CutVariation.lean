import JointEntropy.CutDefs
import JointEntropy.CutLast
import JointEntropy.CutSample
import JointEntropy.CutDifference

/-! Weighted variation of the upper-corner approximation. The weight
is integrated exactly on each face, even at the terminal wall. -/
noncomputable section
open MeasureTheory Set Function Teichmuller Filter
namespace JointEntropy.Grid

variable {d m : ℕ} {u w : Pt d → ℝ} {ε : ℝ}

private theorem last_top (x : Cell d m) (i : Fin d) (h : ¬ (x i).val+1 < m) :
    topPoint x i = 1 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (x i).isLt)
  have he : (x i).val+1 = m := by omega
  rw [topPoint, ← Nat.cast_add_one, he, div_self hm.ne']

/-- Compare the actual mixed sample w(y') u(top x) with w(y') u(y'),
where y' is the projection onto the terminal wall. -/
private theorem terminal_error (hu : Continuous u) (hw : Continuous w)
    (i : Fin d) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (x : Cell d m) (y : Pt d), y ∈ box x → ¬(x i).val+1 < m →
      w (update y i 1) * u (topPoint x) ≤ w (update y i 1) * u (update y i 1) + ε := by
  let C := Icc (0 : Pt d) 1
  let f (p : Pt d × Pt d) := w (update p.1 i 1) * u (update p.2 i 1)
  have hc : IsCompact C := isCompact_Icc
  have hf : Continuous f :=
    (hw.comp (continuous_fst.update i continuous_const)).mul
      (hu.comp (continuous_snd.update i continuous_const))
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((hc.prod hc).uniformContinuousOn_of_continuous hf.continuousOn) ε he
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually
    (eventually_lt_nhds hδ)] with m hm
  intro x y hy hx
  have hdist : dist (y, topPoint x) (y, y) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact (topPoint_dist hy).trans_lt hm
  have h' := h (y, topPoint x) ⟨box_mem hy, topPoint_mem x⟩
    (y, y) ⟨box_mem hy, box_mem hy⟩ hdist
  have htop : update (topPoint x) i 1 = topPoint x := by
    rw [← last_top x i hx, update_eq_self]
  rw [Real.dist_eq, abs_lt] at h'
  dsimp only [f] at h'
  rw [htop] at h'
  linarith only [h'.2]

private theorem unit_add_constant {f : Pt d → ℝ} (hf : Continuous f) (e : ℝ) :
    (∫ y in unit d, f y + e) = (∫ y in unit d, f y) + e := by
  rw [integral_add (unit_integrable hf) (unit_integrable continuous_const),
    setIntegral_const, measureReal_def, unit_volume, ENNReal.toReal_one, one_smul]

/-- Interior cells are controlled by the integral of the weighted derivative.
Terminal cells contribute one copy of the upper wall. Since both the unit
cube and the upper face have measure one, their errors add to ε. -/
theorem variation_bound {d : ℕ} {u w : Pt d → ℝ} (hu : ContDiff ℝ 1 u)
    (hu0 : ∀ y, 0 ≤ u y) (hw : Continuous w) (hw0 : ∀ y, 0 ≤ w y)
    (i : Fin d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, gridVar w i (fun x : Cell d m => u (topPoint x)) ≤
      smoothVar w i u + ε := by
  let e := ε/2
  have he' : 0 < e := half_pos he
  filter_upwards [eventually_gt_atTop (0:ℕ), interior_error hu hw i he',
    terminal_error hu.continuous hw i he'] with m hm hI hL
  have : NeZero m := ⟨hm.ne'⟩
  let f := fun y => w y * |direction u i y|
  let g := fun y => w y * u y
  let v := fun x : Cell d m => u (topPoint x)
  have hf : Continuous f := hw.mul (direction_continuous hu i).abs
  have hg : Continuous g := hw.mul hu.continuous
  have hf' : Continuous (fun y => f y + e) := hf.add continuous_const
  have hg' : Continuous (fun y => g y + e) := hg.add continuous_const
  have hwall : Continuous (fun y : Pt d => update y i 1) :=
    continuous_id'.update i continuous_const
  have hcell (x : Cell d m) :
      topWall w i x * |v x - after x i v| ≤
      (∫ y in box x, f y + e) + (if (x i).val+1 < m then (0:ℝ)
        else (m:ℝ)*(∫ y in box x, g (update y i 1) + e)) := by
    have hbox {k : Pt d → ℝ} (hk : Continuous k) : IntegrableOn k (box x) volume :=
      (unit_integrable hk).mono_set (box_sub_unit x)
    by_cases h : (x i).val+1 < m
    · rw [ite_eq_left h, add_zero, topWall, ← integral_const_mul, ← integral_mul_const]
      refine setIntegral_mono_on (hbox ?_) (hbox hf') (box_measurable x) (fun y hy => hI x y hy h)
      exact (continuous_const.mul
        (hw.comp (continuous_id'.update i continuous_const))).mul continuous_const
    · have hn : 0 ≤ ∫ y in box x, f y + e :=
        setIntegral_nonneg (box_measurable x) (fun y _ =>
          add_nonneg (mul_nonneg (hw0 y) (abs_nonneg _)) he'.le)
      rw [ite_eq_right h, topWall, after, dite_eq_right h, sub_zero, abs_of_nonneg (hu0 _),
        last_top x i h, mul_assoc, ← integral_mul_const]
      apply le_add_of_nonneg_of_le hn
      exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hbox ((hw.comp hwall).mul continuous_const))
          (hbox (hg'.comp hwall)) (box_measurable x) (fun y hy => hL x y hy h))
        (Nat.cast_nonneg m)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hcell x)
  rw [Finset.sum_add_distrib, sum_box_integral m hf', last_slab (m := m) i hg',
    unit_add_constant hf, unit_add_constant (f := fun y => g (update y i 1)) (hg.comp hwall)] at hs
  refine hs.trans_eq ?_
  change (∫ y in unit d, f y) + e + ((∫ y in unit d, g (update y i 1)) + e) =
    (∫ y in unit d, f y) + (∫ y in unit d, g (update y i 1)) + ε
  unfold e
  ring

end JointEntropy.Grid
end

