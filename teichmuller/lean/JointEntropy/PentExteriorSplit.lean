import JointEntropy.PentExteriorPayment
import JointEntropy.TenRange

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

open Quart Teichmuller
open PentProjection (inner)
variable {I D : Set ℝ}

def outer (p : ℝ) (I D : Set ℝ) := ∫ u in Ioo (0:ℝ) 1 \ D, PentProjection.inner p I u

theorem inner_pos (hp : 1 < p) (h : MeasurableSet I) (u : ℝ) : 0 ≤ PentProjection.inner p I u := by
  refine setIntegral_nonneg measurableSet_Ioo fun s hs => mul_nonneg ?_ (density_nonneg hp hs)
  exact le_min hs.1.le (setIntegral_nonneg (h.inter measurableSet_Ioo)
    fun _ hy => le_min zero_le_one (div_nonneg hs.1.le (sub_nonneg.mpr hy.2.2.le)))

theorem inner_int (hp : 1 < p) (h : MeasurableSet I) {S : Set ℝ} (hf : volume S ≠ ⊤) :
    IntegrableOn (PentProjection.inner p I) S := IntegrableOn.of_bound hf.lt_top
      (inner_meas p h).aestronglyMeasurable 1 (Filter.Eventually.of_forall (inner_bound hp h))

theorem inner_price (hp : 1 < p) (h : Track I) {u v : ℝ} (hv : v ∈ Icc (0:ℝ) 1)
    (ht : tailLen I u ≤ v) : PentProjection.inner p I u ≤ ω p v := by
  rw [← integral_cap hp hv]
  refine integral_mono_of_nonneg ?_ (integrable_cap hp v).integrable ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact mul_nonneg (le_min hs.1.le (setIntegral_nonneg (h.meas.inter measurableSet_Ioo)
      fun _ hy => le_min zero_le_one (div_nonneg hs.1.le (sub_nonneg.mpr hy.2.2.le)))) (density_nonneg hp hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  refine mul_le_mul_of_nonneg_right (min_le_min le_rfl (le_trans ?_ ht)) (density_nonneg hp hs)
  have hi : IntegrableOn (fun _ => (1:ℝ)) (I ∩ Ioo u 1) :=
    integrableOn_const (measure_ne_top_of_subset inter_subset_right measure_Ioo_lt_top.ne)
  have hm := h.meas.inter (measurableSet_Ioo (a := u) (b := 1))
  have h₀ := integral_mono_of_nonneg (ae_restrict_of_forall_mem hm (fun _ hy =>
    le_min zero_le_one (div_nonneg hs.1.le (sub_nonneg.mpr hy.2.2.le)))) hi.integrable
    (ae_restrict_of_forall_mem hm fun _ _ => min_le_left _ _)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,tailLen] using h₀

theorem split_angle (hp : p ∈ Ioc (1:ℝ) 9.411) (h : Track I) (hd : Track D) (hs : I ⊆ D) :
    PentProjection.angle p I ≤ (volume.real D - volume.real I) * ω p (volume.real I / volume.real D) +
      outer p I D := by
  let G := Ioo (0:ℝ) 1 \ D
  let F := Ioo (0:ℝ) 1 \ I
  let r := volume.real I
  let L := volume.real D
  let v := tailLen I 0
  have hv : v ∈ Icc (0:ℝ) 1 := tailLen_mem h le_rfl
  have hr : 0 < r := h.pos
  have hL : 0 < L := hd.pos
  have hrL : r ≤ L := measureReal_mono hs hd.finite
  have he : r/L ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr hL,(div_le_one hL).mpr hrL⟩
  have hG : MeasurableSet G := measurableSet_Ioo.diff hd.meas
  have hF : MeasurableSet F := measurableSet_Ioo.diff h.meas
  have hg : G ⊆ F := sdiff_subset_sdiff_right hs
  have hf : volume F ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  have hi := inner_int hp.1 h.meas hf
  have hpp : p ∈ Ioc (1:ℝ) Cross.P := ⟨hp.1,hp.2.trans (by norm_num [Cross.P])⟩
  have upper {S : Set ℝ} (hm : MeasurableSet S) (hh : S ⊆ F) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
      (hle : v ≤ a) : (∫ u in S, PentProjection.inner p I u) ≤ volume.real S * ω p a := by
    rw [← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (hi.mono_set hh) (integrableOn_const (measure_ne_top_of_subset hh hf))
      hm fun _ hu => inner_price hp.1 h ha ((tailLen_anti h (hh hu).1.1.le).trans hle)
  rcases le_total (r/L) v with hv₀|hv₀
  · have hvp := he.1.trans_le hv₀
    have hvr : v ≤ r := measureReal_mono inter_subset_left h.finite
    have hff : volume.real F = 1-v := by
      have ht := measureReal_inter_add_sdiff (μ := volume) (s := Ioo 0 1) h.meas measure_Ioo_lt_top.ne
      rw [inter_comm,Real.volume_real_Ioo_of_le zero_le_one] at ht
      unfold F v tailLen; linarith only [ht]
    have id₀ (x : ℝ) (hx : 0 < x) : x * heightFactor p x = (1-x)*ω p x := by
      unfold heightFactor ω; field_simp
    have h₀ : 0 ≤ heightFactor p v := by
      apply nonneg_of_mul_nonneg_right _ hvp
      rw [id₀ _ hvp]
      exact mul_nonneg (sub_nonneg.mpr hv.2) (omega_mem hpp hv).1
    have hm := heightFactor_antitone hp.1.le he ⟨hvp,hv.2⟩ hv₀
    have ht := mul_le_mul hvr hm h₀ hr.le
    rw [id₀ _ hvp,show r * heightFactor p (r/L) = (L-r)*ω p (r/L) by
      rw [show r * heightFactor p (r/L) = L * (r/L * heightFactor p (r/L)) by field_simp,
        id₀ _ he.1]; field_simp] at ht
    have hi₀ := upper hF Subset.rfl hv le_rfl
    rw [hff] at hi₀
    exact (hi₀.trans ht).trans (le_add_of_nonneg_right (setIntegral_nonneg hG fun u _ => inner_pos hp.1 h.meas u))
  have hsub : F \ G ⊆ D \ I := fun _ hx => ⟨by_contra fun h₀ => hx.2 ⟨hx.1.1,h₀⟩,hx.1.2⟩
  have hb := measureReal_mono hsub (measure_ne_top_of_subset sdiff_subset hd.finite)
  rw [measureReal_sdiff hs h.meas hd.finite] at hb
  have hsplit : PentProjection.angle p I = (∫ u in F \ G, PentProjection.inner p I u) + outer p I D := by
    have dis : Disjoint (F \ G) G := disjoint_left.mpr fun _ hu hu' => hu.2 hu'
    unfold outer
    rw [← setIntegral_union dis hG (hi.mono_set sdiff_subset) (hi.mono_set hg),sdiff_union_of_subset hg]
    rfl
  rw [hsplit]
  exact add_le_add ((upper (hF.diff hG) sdiff_subset (Ioc_subset_Icc_self he) hv₀).trans
    (mul_le_mul_of_nonneg_right hb (omega_mem hpp (Ioc_subset_Icc_self he)).1)) le_rfl

end JointEntropy.Grid.PentExterior
