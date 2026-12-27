import JointEntropy.PentPoolPrice

noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

open MeasureTheory PentProjection
variable [NeZero m] {p s : ℝ}

theorem segment_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) (i : Fin m) :
    tariff (s*m) i / m ≤ ∫ y in segment i, min 1 (s/(1-y)) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have ht : size (Set.Ici i) = (m:ℝ) - i.val := by
    rw [size,Set.ncard_eq_toFinset_card (Set.Ici i),
      show (Set.Ici i).toFinite.toFinset = Finset.Ici i by ext; simp,Fin.card_Ici,Nat.cast_sub i.isLt.le]
  have hi : IntegrableOn (fun y => min 1 (s/(1-y))) (segment i) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [ae_restrict_mem (segment_measurable i)] with y hy
    rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hs.1.le
      (sub_nonneg.mpr (segment_sub i hy).2.le)))]
    exact min_le_left _ _
  have h := setIntegral_mono_on (integrableOn_const (C := tariff (s*m) i) measure_Ioo_lt_top.ne)
    hi (segment_measurable i) (fun y hy => show tariff (s*m) i ≤ min 1 (s/(1-y)) by
      rw [tariff,ht]
      apply min_le_min le_rfl
      have hu : 0 < (m:ℝ)-i.val := sub_pos.mpr (by exact_mod_cast i.isLt)
      have hlo := (div_lt_iff₀ hm).mp hy.1
      rw [div_le_div_iff₀ hu (sub_pos.mpr (segment_sub i hy).2)]
      linarith only [mul_le_mul_of_nonneg_left hlo.le hs.1.le])
  have hseg := segment_length i
  unfold segment at hseg
  rw [setIntegral_const,hseg,smul_eq_mul,one_div,inv_mul_eq_div] at h
  exact h

theorem strip_bound (hs : s ∈ Set.Ioo (0:ℝ) 1) (B : Set (Fin m)) [Fintype B] :
    (∑ i ∈ B.toFinset, tariff (s*m) i) / m ≤ ∫ y in strip B, min 1 (s/(1-y)) := by
  have he : strip B = ⋃ i ∈ B.toFinset, segment i := by simp [strip]
  have hd : (↑B.toFinset : Set (Fin m)).PairwiseDisjoint segment := fun _ _ _ _ h => segment_disjoint h
  have hi (i : Fin m) : IntegrableOn (fun y => min 1 (s/(1-y))) (segment i) := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards [ae_restrict_mem (segment_measurable i)] with y hy
    rw [Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hs.1.le
      (sub_nonneg.mpr (segment_sub i hy).2.le)))]
    exact min_le_left _ _
  rw [he, integral_biUnion_finset _ (fun i _ => segment_measurable i) hd (fun i _ => hi i),sum_div]
  exact sum_le_sum fun i _ => segment_bound hs i

omit [NeZero m] in
private theorem cells_order {i j : Fin m} {x y : ℝ} (h : i < j) (hx : x ∈ segment i)
    (hy : y ∈ segment j) : x < y := by
  have hs : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Fin.lt_def.mp h
  exact (hx.2.trans_le (div_le_div_of_nonneg_right hs (Nat.cast_nonneg m))).trans hy.1


omit [NeZero m] in
private theorem tail_cell {j : Fin m} {w : ℝ} (hj : j ∉ A) (hw : w ∈ segment j) :
    strip A ∩ Set.Ioo w 1 = strip (A ∩ Set.Ioi j) := by
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    obtain ⟨i,hi,hyi⟩ := mem_strip.mp hy
    have hne : i ≠ j := fun e => hj (e ▸ hi)
    have hij : j < i :=
      lt_of_not_ge fun h => (cells_order (lt_of_le_of_ne h hne) hyi hw).not_ge hy'.1.le
    exact mem_strip.mpr ⟨i,⟨hi,hij⟩,hyi⟩
  · intro hy
    obtain ⟨i,⟨hi,hji⟩,hyi⟩ := mem_strip.mp hy
    exact ⟨mem_strip.mpr ⟨i,hi,hyi⟩,cells_order hji hw hyi,(segment_sub i hyi).2⟩

set_option maxHeartbeats 800000 in
theorem item_le (hp : 1 < p) (hs : s ∈ Set.Ioo (0:ℝ) 1) {i : Fin m} {w : ℝ}
    (hi : i ∉ A) (hw : w ∈ segment i) : item p A i s ≤ cost s (strip A) w * density p s := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have he : (∑ j, if i < j then bit A j * tariff (s*m) j else 0) =
      ∑ j ∈ (A ∩ Set.Ioi i).toFinset, tariff (s*m) j := by
    rw [show (A ∩ Set.Ioi i).toFinset = Finset.univ.filter (fun j => j ∈ A ∧ i < j) by ext; simp,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> by_cases a : j ∈ A <;> simp [bit,h,a]
  rw [item,chargeAt,show bit A i = 0 from ite_eq_right hi,sub_zero,one_mul,he,
    ← min_div_div_right hm.le,mul_div_cancel_right₀ _ hm.ne',cost,tail_cell hi hw]
  have h := strip_bound hs (A ∩ Set.Ioi i)
  exact mul_le_mul_of_nonneg_right (min_le_min le_rfl h) (density_nonneg hp hs)

end JointEntropy.Grid.Pool
