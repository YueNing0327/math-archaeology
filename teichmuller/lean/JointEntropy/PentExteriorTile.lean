import JointEntropy.PentExteriorHigh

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

def gap (B : Set (Fin m)) (i : Fin m) := rank B i - frac B
def beamCell (B : Set (Fin m)) (i : Fin m) (t : ℝ) :=
  ∫ z in segment i, rate (max (frac B) z) t

theorem cell_value (ht : 0 < t) (B : Set (Fin m)) (i : Fin m) :
    (∫ w in tile t i, beam t (frac B) w) = beamCell B i t := by
  let a := (i.val:ℝ)/m
  let b := ((i.val:ℝ)+1)/m
  have he : tile t i = Ioo (a/t) (b/t) := by
    ext w
    simp only [tile,dilation,segment,mem_ofPred_eq,mem_Ioo,div_inv_eq_mul,div_lt_iff₀ ht,lt_div_iff₀ ht,a,b]
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  let f (z : ℝ) := rate (max (frac B) z) t
  rw [he,show beam t (frac B) = fun w => t * f (w*t) from rfl,integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right hab ht.le),
    ← smul_eq_mul,intervalIntegral.smul_integral_comp_mul_right,div_mul_cancel₀ _ ht.ne',
    div_mul_cancel₀ _ ht.ne',intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  rfl

theorem cell_mem (hB : nz B) (i : Fin m) (t : ℝ) :
    beamCell B i t ∈ Icc 0 ((1/(m:ℝ))*(8.94/frac B)) := by
  have h₀ : 0 < frac B := hB
  have hm (z : ℝ) := rate_mem (h₀.trans_le (le_max_left (frac B) z)) t
  refine ⟨setIntegral_nonneg (segment_measurable i) (fun z _ => (hm z).1),?_⟩
  rw [← segment_length i,← smul_eq_mul,← setIntegral_const]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (hm z).1)
    (integrableOn_const measure_Ioo_lt_top.ne).integrable (Filter.Eventually.of_forall fun z =>
      (hm z).2.trans (div_le_div_of_nonneg_left (by norm_num) h₀ (le_max_left _ _)))

theorem cell_product (hB : nz B) (i : Fin m) {S : Set ℝ} (hs : MeasurableSet S) (hf : volume S ≠ ⊤) :
    Integrable (Function.uncurry (fun z y => rate (max (frac B) z) y))
      ((volume.restrict (segment i)).prod (volume.restrict S)) := by
  have h₀ : 0 < frac B := hB
  refine product_bound (segment_measurable i) hs measure_Ioo_lt_top.ne hf (b := 8.94/frac B)
    (rate_meas (measurable_const.max measurable_fst) measurable_snd) ?_
  intro z _ y _
  have h := rate_mem (h₀.trans_le (le_max_left (frac B) z)) y
  exact ⟨h.1,h.2.trans (div_le_div_of_nonneg_left (by norm_num) h₀ (le_max_left _ _))⟩

theorem high_grid (hp : p ∈ Icc (2:ℝ) 9.411) (ht : frac B < t) (ha : nz A) (hb : nz B) (hs : A ⊆ B) :
    t * outer p (stretch t A) (stretch t B) ≤
      ∑ i ∈ A.toFinset, gap B i * beamCell B i t := by
  have hL : 0 < frac B := hb
  have ht₀ := hL.trans ht
  have h := stretch_track ht₀ ha
  have hd := stretch_track ht₀ hb
  have hi : IntegrableOn (fun w => beam t (frac B) w * holes (stretch t B) (min w 1)) (stretch t A) := by
    refine Integrable.mono' (((tails_swap h hd).2.1).const_mul (t*(8.94/frac B)))
      ((beam_meas t _).aestronglyMeasurable.mul (tails_swap h hd).2.1.aestronglyMeasurable) ?_
    filter_upwards with w
    have hw := beam_mem ht₀ hL w
    unfold holes
    rw [Real.norm_of_nonneg (mul_nonneg hw.1 measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_right hw.2 measureReal_nonneg
  have hu : stretch t A = ⋃ j ∈ A.toFinset, tile t j := by ext; simp [mem_stretch]
  have hsub (j : Fin m) (hj : j ∈ A.toFinset) : tile t j ⊆ stretch t A :=
    fun _ hy => mem_stretch.mpr ⟨j,A.mem_toFinset.mp hj,hy⟩
  have hdj : (↑A.toFinset : Set (Fin m)).PairwiseDisjoint (tile t) :=
    fun _ _ _ _ hh => tile_disjoint t hh
  refine (mul_le_mul_of_nonneg_left (high hp hL ht h hd) ht₀.le).trans ?_
  rw [hu,integral_biUnion_finset _ (fun j _ => tile_meas t j) hdj
    (fun j hj => hi.mono_set (hsub j hj)),Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi₀ => ?_
  have hf := measure_ne_top_of_subset (hsub i hi₀) h.finite
  have hb₀ : IntegrableOn (beam t (frac B)) (tile t i) := by
    refine IntegrableOn.of_bound hf.lt_top (beam_meas t _).aestronglyMeasurable (t*(8.94/frac B)) ?_
    exact Filter.Eventually.of_forall fun w => (Real.norm_of_nonneg (beam_mem ht₀ hL w).1).le.trans
      (beam_mem ht₀ hL w).2
  rw [← cell_value ht₀,← integral_const_mul,← integral_const_mul]
  refine setIntegral_mono_on ((hi.mono_set (hsub i hi₀)).const_mul _) (hb₀.const_mul _) (tile_meas t i) ?_
  intro w hw
  have hg := rank_lower ht₀ (hs (A.mem_toFinset.mp hi₀)) hw
  rw [nlen,← le_sub_iff_add_le',← sub_div,le_div_iff₀ ht₀] at hg
  unfold gap
  linarith only [mul_le_mul_of_nonneg_left hg (beam_mem ht₀ hL w).1]

end JointEntropy.Grid.PentExterior
