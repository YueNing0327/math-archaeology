import JointEntropy.SitePlane

/-! At each position of the transposed plane the occupied length
and the charge on the complementary gaps together cost at most t.
Empty columns are excluded from the moment, and contribute zero. -/

open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.Site
open Ramp Quart JointEntropy.Cross

variable {m : ℕ} {p t : ℝ}

private theorem angle_gap (hp : 1 < p) {D : Set ℝ}
    (hD : D ⊆ Ioo 0 1) (hm : MeasurableSet D) :
    angle p D ≤ 1 - volume.real D := by
  have hp0 := zero_lt_one.trans hp
  have hn : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  have hw (w : ℝ) (_ : w ∈ Ioo 0 1 \ D) : ‖ω p (tailLen D w)‖ ≤ 1 := by
    have hv : tailLen D w ≤ 1 :=
      (measureReal_mono (inter_subset_left.trans hD) measure_Ioo_lt_top.ne).trans_eq
        (by norm_num [Real.volume_real_Ioo])
    have hv' : 0 ≤ tailLen D w := measureReal_nonneg
    have hr := Real.rpow_le_one (sub_nonneg.mpr hv) (sub_le_self _ hv') hp0.le
    rw [ω, Real.norm_of_nonneg (mul_nonneg hn (sub_nonneg.mpr hr))]
    exact (mul_le_of_le_one_right hn
      (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr hv) p))).trans
        (sub_le_self _ (by positivity))
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (lt_of_le_of_lt (measure_mono sdiff_subset) measure_Ioo_lt_top) hw
  rw [Real.norm_eq_abs, one_mul, measureReal_sdiff hD hm measure_Ioo_lt_top.ne,
    Real.volume_real_Ioo_of_le zero_le_one, sub_zero] at h
  exact (le_abs_self _).trans h

theorem scaled_add_len (hp : 1 < p) (A : Set (Fin m)) (ht : 0 < t) :
    scaled p A t + len A t ≤ t := by
  have hs : dilation t⁻¹ (cut A t) ⊆ Ioo 0 1 := by
    have he := dilate_prefix (inv_pos.mpr ht) t
    rw [inv_mul_cancel₀ ht.ne'] at he
    rw [← he]
    exact fun _ hx => hx.2
  have hm : MeasurableSet (dilation t⁻¹ (cut A t)) :=
    (cut_measurable A t).preimage (measurable_id'.div_const _)
  have h := mul_le_mul_of_nonneg_left (angle_gap hp hs hm) ht.le
  rw [dilate_volume (inv_pos.mpr ht), mul_sub, mul_one, mul_inv_cancel_left₀ ht.ne'] at h
  rw [scaled_cut p A ht]
  exact le_sub_iff_add_le.mp h

private theorem column_cap (hp : 1 < p) (A : Set (Fin m)) (x : Fin m) :
    (∫ t in segment x, scaled p A t) + (∫ t in segment x, len A t) ≤ ∫ t in segment x, t := by
  have hs : segment x ⊆ Icc (0:ℝ) 1 := (segment_sub x).trans Ioo_subset_Icc_self
  have ha : IntegrableOn (scaled p A) (segment x) :=
    ((scaled_cont hp A).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set hs
  have hl : IntegrableOn (len A) (segment x) := (len_continuous A).integrableOn_Icc.mono_set hs
  rw [← integral_add ha.integrable hl.integrable]
  exact setIntegral_mono_on (ha.add hl) (continuous_id'.integrableOn_Icc.mono_set hs)
    (segment_measurable x) fun t ht => scaled_add_len hp A (segment_sub x ht).1

private theorem moment_by_cell (A : Set (Fin m)) :
    moment A = ∑ x, A.indicator (fun j => ∫ t in segment j, t) x := by
  have he : strip A = ⋃ j ∈ A.toFinset, segment j := by simp [strip]
  have hd : (↑A.toFinset : Set (Fin m)).PairwiseDisjoint segment :=
    fun _ _ _ _ h => segment_disjoint h
  have hi (j : Fin m) : IntegrableOn (fun t => t) (segment j) :=
    continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [moment, he, integral_biUnion_finset _ (fun j _ => segment_measurable j) hd (fun j _ => hi j)]
  simpa using (Finset.sum_indicator_subset (fun j => ∫ t in segment j, t)
    (Finset.subset_univ A.toFinset)).symm

theorem shadow_cap {m : ℕ} [NeZero m] {p : ℝ} (hp : 1 < p) (I J : Rows m)
    (h : ∀ x y, x ∈ I y ↔ y ∈ J x) :
    moneyAngle p I + shadow I ≤ moment (Quart.deck J) := by
  have he (x : Fin m) : col I x = J x := Set.ext (h x)
  rw [moneyAngle, shadow, ← Finset.sum_add_distrib, moment_by_cell]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [he x]
  by_cases hx : x ∈ Quart.deck J
  · rw [indicator_of_mem hx]
    exact column_cap hp (J x) x
  rw [indicator_of_notMem hx]
  have hj : J x = ∅ := by
    refine not_nonempty_iff_eq_empty.mp fun hn => hx ?_
    change 0 < ((J x).ncard:ℝ)/m
    exact div_pos (Nat.cast_pos.mpr ((ncard_pos (J x).toFinite).mpr hn))
      (Nat.cast_pos.mpr (NeZero.pos m))
  have hd (t : ℝ) : dilation t⁻¹ (∅ : Set ℝ) = ∅ := by ext; simp [dilation]
  simp [hj, scaled, strip, hd, angle, ω, tailLen, len, cut]

end JointEntropy.Grid.Site
