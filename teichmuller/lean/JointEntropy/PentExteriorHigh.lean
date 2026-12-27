import JointEntropy.PentExteriorSwap

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

open Quart Teichmuller
open PentProjection (inner)
variable {I D : Set ℝ}
open Function
def beam (t L w : ℝ) := t * rate (max L (w*t)) t

theorem beam_meas (t L : ℝ) : Measurable (beam t L) :=
  measurable_const.mul (rate_meas (measurable_const.max (measurable_id.mul_const t)) measurable_const)

theorem beam_mem (ht : 0 < t) (hL : 0 < L) (w : ℝ) : beam t L w ∈ Icc 0 (t*(8.94/L)) := by
  have a := rate_mem (hL.trans_le (le_max_left L (w*t))) t
  exact ⟨mul_nonneg ht.le a.1,mul_le_mul_of_nonneg_left
    (a.2.trans (div_le_div_of_nonneg_left (by norm_num) hL (le_max_left _ _))) ht.le⟩

theorem high (hp : p ∈ Icc (2:ℝ) 9.411) (hL : 0 < L) (ht : L < t)
    (h : Track I) (hd : Track D) :
    outer p I D ≤ ∫ w in I, beam t L w * holes D (min w 1) := by
  let G := Ioo (0:ℝ) 1 \ D
  let F (w u : ℝ) := if u < w then beam t L w else 0
  have hG : MeasurableSet G := measurableSet_Ioo.diff hd.meas
  have hf : volume G ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  have ht₀ := hL.trans ht
  have hi : Integrable (uncurry F) ((volume.restrict I).prod (volume.restrict G)) := by
    refine product_bound h.meas hG h.finite hf (b := t*(8.94/L)) ?_ ?_
    · exact ((beam_meas t L).comp measurable_fst).ite
        (measurableSet_lt measurable_snd measurable_fst) measurable_const
    intro w _ u _
    unfold F; split
    · exact beam_mem ht₀ hL _
    exact left_mem_Icc.mpr (by positivity)
  have hleft (w : ℝ) : (∫ u in G, F w u) = beam t L w * holes D (min w 1) := by
    have he : F w = (Iio w).indicator (fun _ => beam t L w) := by ext; simp [F,indicator_apply]
    have hset : G ∩ Iio w = Ioo 0 (min w 1) \ D := by
      ext u; simp only [G,mem_inter_iff,mem_sdiff,mem_Ioo,mem_Iio,lt_min_iff]; tauto
    rw [he,setIntegral_indicator measurableSet_Iio,hset,setIntegral_const,smul_eq_mul,mul_comm,holes]
  simp_rw [← hleft]
  rw [integral_integral_swap hi]
  have hp₁ : 1 < p := by linarith only [hp.1]
  refine setIntegral_mono_on (inner_int hp₁ h.meas hf) hi.integral_prod_right hG ?_
  intro u hu
  refine (fee_swap hp.1 h hu.1.1.le).trans ?_
  have he : (fun w => F w u) = (Ioi u).indicator (beam t L) := by ext; simp [F,indicator_apply]
  rw [he,setIntegral_indicator measurableSet_Ioi]
  have hb : IntegrableOn (beam t L) I := by
    refine IntegrableOn.of_bound h.finite.lt_top (beam_meas t L).aestronglyMeasurable (t*(8.94/L)) ?_
    exact Filter.Eventually.of_forall fun w => (Real.norm_of_nonneg (beam_mem ht₀ hL w).1).le.trans
      (beam_mem ht₀ hL w).2
  have hs : I ∩ Ioo u 1 ⊆ I ∩ Ioi u := inter_subset_inter_right _ Ioo_subset_Ioi_self
  refine le_trans ?_ (setIntegral_mono_set (hb.mono_set inter_subset_left)
    (Filter.Eventually.of_forall fun w => (beam_mem ht₀ hL w).1) (Filter.Eventually.of_forall hs))
  have hm : MeasurableSet (I ∩ Ioo u 1) := h.meas.inter measurableSet_Ioo
  refine integral_mono_of_nonneg ?_ (hb.mono_set inter_subset_left).integrable ?_
  · filter_upwards [ae_restrict_mem hm] with w hw
    exact div_nonneg (omega_mem ⟨hp₁,hp.2.trans (by norm_num [Cross.P])⟩
      ⟨sub_nonneg.mpr hw.2.2.le,sub_le_self _ (h.sub hw.1).le⟩).1 (sub_nonneg.mpr hw.2.2.le)
  filter_upwards [ae_restrict_mem hm] with w hw
  have hw₀ := h.sub hw.1
  have hwt : w*t < t := mul_lt_of_lt_one_left ht₀ hw.2.2
  have hz := max_lt ht hwt
  have ha := curve_major ⟨hp₁,hp.2⟩ (mul_pos hw₀ ht₀) hwt (le_max_right L (w*t))
    (hL.trans_le (le_max_left _ _)) hz.le
  rw [mul_div_cancel_right₀ _ ht₀.ne',show t-w*t = (1-w)*t by ring,← div_div] at ha
  rw [beam,rate,ite_eq_left hz,mul_comm]
  exact (div_le_iff₀ ht₀).mp ha

end JointEntropy.Grid.PentExterior
