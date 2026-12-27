import JointEntropy.PentExteriorTile

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

open Quart Teichmuller
open PentProjection (inner)
variable {I D : Set ℝ}
variable {A B : Set (Fin m)}

def lowFee (B : Set (Fin m)) := (Ioc (0:ℝ) (frac B)).indicator (fun t => holes (strip B) (min t 1))

theorem low_nn (B : Set (Fin m)) (t : ℝ) : 0 ≤ lowFee B t :=
  indicator_nonneg (fun _ _ => measureReal_nonneg) _

theorem low_outer (hp : 1 < p) (ht : 0 < t) (hl : t ≤ frac B) (A : Set (Fin m)) :
    t * outer p (stretch t A) (stretch t B) ≤ lowFee B t := by
  let G := Ioo (0:ℝ) 1 \ stretch t B
  have h₀ : outer p (stretch t A) (stretch t B) ≤ volume.real G := by
    have hm : MeasurableSet G := measurableSet_Ioo.diff (stretch_meas _ _)
    have hf : volume G ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
    have h := setIntegral_mono_on (inner_int hp (stretch_meas t A) hf)
      (integrableOn_const (C := (1:ℝ)) hf) hm (fun w _ =>
        (le_abs_self _).trans (inner_bound hp (stretch_meas t A) w))
    rw [setIntegral_const,smul_eq_mul,mul_one] at h
    exact h
  have he : G = dilation t⁻¹ (Ioo 0 t \ strip B) := by
    ext w
    simp only [G,stretch,dilation,mem_ofPred_eq,mem_sdiff,mem_Ioo,div_inv_eq_mul,
      mul_pos_iff_of_pos_right ht,mul_lt_iff_lt_one_left ht]
  refine (mul_le_mul_of_nonneg_left h₀ ht.le).trans_eq ?_
  rw [he,dilate_volume (inv_pos.mpr ht),mul_inv_cancel_left₀ ht.ne',lowFee,
    indicator_of_mem (show t ∈ Ioc (0:ℝ) (frac B) from ⟨ht,hl⟩),min_eq_left (hl.trans (frac_mem B).2),holes]

theorem strip_data (hb : nz B) : Track (strip B) :=
  ⟨strip_measurable B,(strip_sub B).trans Ioo_subset_Ioi_self,
    measure_ne_top_of_subset (strip_sub B) measure_Ioo_lt_top.ne,by rw [strip_volume]; exact hb⟩

theorem low_data (hb : nz B) : Integrable (lowFee B) ∧
    (∫ t in Ioo (0:ℝ) 1, lowFee B t) ≤ (1/(m:ℝ))*∑ i ∈ B.toFinset, gap B i := by
  let P := Ioc (0:ℝ) (frac B)
  have hp : Track P := ⟨measurableSet_Ioc,Ioc_subset_Ioi_self,measure_Ioc_lt_top.ne,by
    rw [show P = Ioc (0:ℝ) (frac B) from rfl,Real.volume_real_Ioc_of_le (frac_mem B).1,sub_zero]; exact hb⟩
  have hd := strip_data hb
  obtain ⟨hi,hj,he⟩ := tails_swap hp hd
  have hl : Integrable (lowFee B) := hj.integrable_indicator measurableSet_Ioc
  refine ⟨hl,?_⟩
  obtain ⟨hi₁,hj₁,he₁⟩ := tails_swap hd hd
  have hle : (∫ t in Ioo (0:ℝ) 1, lowFee B t) ≤ ∫ y in strip B, holes (strip B) (min y 1) := by
    refine (setIntegral_le_integral hl (Filter.Eventually.of_forall (low_nn B))).trans ?_
    rw [lowFee,integral_indicator measurableSet_Ioc,← he₁]
    change (∫ y in P, holes (strip B) (min y 1)) ≤ _
    rw [← he]
    refine setIntegral_mono_on hi hi₁ (measurableSet_Ioo.diff hd.meas) fun u hu => ?_
    have heq : P ∩ Ioi u = Ioc u (frac B) := by
      ext y; simp only [P,mem_inter_iff,mem_Ioi,mem_Ioc]; grind
    rw [tails,heq,Real.volume_real_Ioc,tails,max_le_iff]
    refine ⟨?_,measureReal_nonneg⟩
    have s := measureReal_inter_add_sdiff (μ := volume) (s := strip B) measurableSet_Ioi hd.finite (t := Ioi u)
    have hsub : strip B \ Ioi u ⊆ Ioc 0 u := fun _ h => ⟨(strip_sub B h.1).1,not_lt.mp h.2⟩
    have z := measureReal_mono (μ := volume) hsub measure_Ioc_lt_top.ne
    rw [Real.volume_real_Ioc_of_le hu.1.1.le] at z
    rw [strip_volume] at s
    linarith only [z,s]
  refine hle.trans ?_
  have hu : strip B = ⋃ i ∈ B.toFinset, segment i := by simp [strip]
  have hsub (i : Fin m) (hi : i ∈ B.toFinset) : segment i ⊆ strip B :=
    fun _ hy => mem_strip.mpr ⟨i,B.mem_toFinset.mp hi,hy⟩
  have hdj : (↑B.toFinset : Set (Fin m)).PairwiseDisjoint segment := fun _ _ _ _ h => segment_disjoint h
  have eq : strip B =ᵐ[volume] ⋃ i ∈ B.toFinset, segment i := by rw [hu]
  rw [setIntegral_congr_set eq]
  rw [integral_biUnion_finset _
    (fun i _ => segment_measurable i) hdj (fun i hi => hj₁.mono_set (hsub i hi)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← segment_length i,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (hj₁.mono_set (hsub i hi)) (integrableOn_const measure_Ioo_lt_top.ne)
    (segment_measurable i) fun z hz => ?_
  have r := rank_lower zero_lt_one (B.mem_toFinset.mp hi) (show z ∈ tile 1 i by simpa [tile,dilation] using hz)
  simp [stretch,dilation,nlen] at r
  unfold gap; linarith only [r]

end JointEntropy.Grid.PentExterior
