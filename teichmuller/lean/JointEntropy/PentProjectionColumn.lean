import JointEntropy.PentProjectionHoles

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


variable {I D : Set ℝ} {v t r L b d : ℝ}

private theorem rich (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hL : 0 < L) (hle : r ≤ L)
    (hm : t ≤ r) (hh : r/L ≤ t) : (1-t)*cap t ≤ (L-r)*cap (r/L) := by
  have hrL := div_pos hr hL
  have h : (1-t)*r ≤ (L-r)*t := by linarith only [(div_le_iff₀ hL).mp hh]
  have h1 : 1-t ≤ L-r := by
    apply le_of_mul_le_mul_right _ (hrL.trans_le hh)
    exact (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr ht.2)).trans h
  rw [cap,cap,mul_min_of_nonneg _ _ (sub_nonneg.mpr hle)]
  refine le_min (mul_le_mul h1 (min_le_left _ _) (le_min (by norm_num)
    (mul_nonneg (by norm_num) ht.1)) (sub_nonneg.mpr hle)) ?_
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr ht.2)).trans ?_
  have h2 : (1-t)*t ≤ (L-r)*(r/L) := by
    have h3 := mul_le_mul_of_nonneg_right (sub_le_sub_left hh 1) ht.1
    have h4 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (hh.trans ht.2))
    exact (h3.trans h4).trans_eq (by field_simp)
  linarith only [h2]

private theorem out_fee (hp : p ∈ Ioc (1:ℝ) 9.411) (hv : v ∈ Icc (0:ℝ) 1)
    (h : v ≤ r) (hb : 0 ≤ b) (hbd : b ≤ d) :
    ω p v ≤ 8.411*(v+b)/(1+d) + cap r*((d-b)/(1+d)) := by
  have hw := cap_bound hp hv
  have hw₁ := hw.trans (min_le_right _ _)
  have hw₂ : ω p v ≤ cap r := hw.trans (min_le_min le_rfl (mul_le_mul_of_nonneg_left h (by norm_num)) : cap v ≤ cap r)
  have hden : 0 < 1+d := by linarith
  rw [← mul_div_assoc,← add_div,le_div_iff₀ hden]
  linarith only [hw₁, mul_le_mul_of_nonneg_right hw₁ hb,
    mul_le_mul_of_nonneg_right hw₂ (sub_nonneg.mpr hbd),
    mul_le_mul_of_nonneg_right hv.2 hb]

private theorem total_fee (h : Track I) (hp : p ∈ Ioc (1:ℝ) 9.411) :
    Cross.angle p I ≤ (1-tailLen I 0) * cap (tailLen I 0) := by
  have hf := measure_ne_top_of_subset (μ := volume) (sdiff_subset (s := Ioo (0:ℝ) 1) (t := I))
    measure_Ioo_lt_top.ne
  have hi := angle_int h (show p ∈ Ioc (1:ℝ) Cross.P from ⟨hp.1,hp.2.trans (by norm_num [Cross.P])⟩)
  have hs : volume.real (Ioo (0:ℝ) 1 \ I) = 1-tailLen I 0 := by
    have he := measureReal_inter_add_sdiff (μ := volume) (s := Ioo 0 1) h.meas measure_Ioo_lt_top.ne
    rw [inter_comm, Real.volume_real_Ioo_of_le zero_le_one] at he
    unfold tailLen
    linarith only [he]
  unfold Cross.angle
  rw [← hs,← smul_eq_mul,← setIntegral_const]
  refine setIntegral_mono_on (hi.mono_set sdiff_subset) (integrableOn_const hf)
    (measurableSet_Ioo.diff h.meas) fun u hu => ?_
  exact (cap_bound hp (tailLen_mem h hu.1.1.le)).trans
    (min_le_min le_rfl (mul_le_mul_of_nonneg_left (tailLen_anti h hu.1.1.le) (by norm_num)))

theorem column_cost (hp : p ∈ Ioc (1:ℝ) 9.411) (h : Track I) (hd : Track D) (hs : I ⊆ D) :
    Cross.angle p I ≤ (volume.real D-volume.real I)*cap (volume.real I/volume.real D) +
      8.411*((∫ u in Ioo 0 1 \ D, tails I u)/(1+tails D 1)) := by
  let G := Ioo (0:ℝ) 1 \ D
  let F := Ioo (0:ℝ) 1 \ I
  let H := F \ G
  let b := tails I 1
  let d := tails D 1
  let r := volume.real I
  let L := volume.real D
  let c := cap (r/L)
  have hr : 0 < r := h.pos
  have hL : 0 < L := hd.pos
  have hrL : r ≤ L := measureReal_mono hs hd.finite
  have hb : 0 ≤ b := measureReal_nonneg
  have hbd : b ≤ d := measureReal_mono (inter_subset_inter_left _ hs)
    (measure_ne_top_of_subset inter_subset_left hd.finite)
  have hd0 := hb.trans hbd
  have hd1 : 0 < 1+d := by positivity
  have hc : 0 ≤ c := le_min (by norm_num) (by positivity)
  have hG : MeasurableSet G := measurableSet_Ioo.diff hd.meas
  have hF : MeasurableSet F := measurableSet_Ioo.diff h.meas
  have hg : G ⊆ F := sdiff_subset_sdiff_right hs
  have hf : volume F ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Ioo_lt_top.ne
  have hg₀ : volume.real G = 1 + d - L := by
    exact eq_sub_of_add_eq' (gaps hd)
  have hf₀ : volume.real F = 1 + b - r := eq_sub_of_add_eq' (gaps h)
  have hh₀ : volume.real H = L-r-(d-b) := by
    rw [show H = F \ G from rfl, measureReal_sdiff hg hG hf,hf₀,hg₀]
    ring
  obtain ht|ht := le_total (r/L) (tailLen I 0)
  · have htr : tailLen I 0 ≤ r := measureReal_mono inter_subset_left h.finite
    exact (total_fee h hp).trans ((rich (tailLen_mem h le_rfl) hr hL hrL htr ht).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (div_nonneg
        (setIntegral_nonneg hG fun _ _ => measureReal_nonneg) hd1.le))))
  let f := fun u => ω p (tailLen I u)
  have hi : IntegrableOn f (Ioo 0 1) := angle_int h ⟨hp.1,hp.2.trans (by norm_num [Cross.P])⟩
  have hiF : IntegrableOn f F := hi.mono_set sdiff_subset
  have hiH : IntegrableOn f H := hiF.mono_set sdiff_subset
  have hiG : IntegrableOn f G := hiF.mono_set hg
  have main : Cross.angle p I = (∫ u in H, f u) + ∫ u in G, f u := by
    have dis : Disjoint H G := disjoint_left.mpr fun _ hu hu' => hu.2 hu'
    have he : H ∪ G = F := sdiff_union_of_subset hg
    rw [← setIntegral_union dis hG hiH hiG,he]
    rfl
  have hH : (∫ u in H, f u) ≤ (L-r-(d-b))*c := by
    rw [← hh₀,← smul_eq_mul,← setIntegral_const]
    refine setIntegral_mono_on hiH (integrableOn_const (measure_ne_top_of_subset sdiff_subset hf))
      (hF.diff hG) fun u hu => ?_
    exact (cap_bound hp (tailLen_mem h hu.1.1.1.le)).trans
      (min_le_min le_rfl (mul_le_mul_of_nonneg_left ((tailLen_anti h hu.1.1.1.le).trans ht) (by norm_num)))
  have hG₁ : (∫ u in G, f u) ≤ 8.411*((∫ u in G, tails I u)/(1+d)) + c*(d-b) := by
    have hi₁ : IntegrableOn (fun u => 8.411*tails I u/(1+d)) G := ((tails_swap h hd).1.const_mul (8.411:ℝ)).div_const (1+d)
    have hi₂ : IntegrableOn (fun _ => c*((d-b)/(1+d))) G :=
      integrableOn_const (measure_ne_top_of_subset hg hf)
    have hm := setIntegral_mono_on hiG (hi₁.add hi₂) hG fun u hu => by
      have hh := out_fee hp (tailLen_mem h hu.1.1.le) ((tailLen_anti h hu.1.1.le).trans ht) hb hbd
      rw [← show tails I u = tailLen I u + b from above_split h hu.1.2.le] at hh
      exact hh
    simp only [Pi.add_apply] at hm
    rw [integral_add hi₁ hi₂,integral_div,integral_const_mul,setIntegral_const,smul_eq_mul] at hm
    refine hm.trans (add_le_add (by rw [mul_div_assoc]) ?_)
    rw [hg₀]
    have hcn : 0 ≤ c*((d-b)/(1+d)) := mul_nonneg hc (div_nonneg (sub_nonneg.mpr hbd) hd1.le)
    refine (mul_le_mul_of_nonneg_right (sub_le_self _ hL.le) hcn).trans_eq ?_
    field_simp
  rw [main]
  change _ ≤ (L-r)*c + 8.411*((∫ u in G, tails I u)/(1+d))
  linarith only [hH,hG₁]

open scoped Classical

theorem scaled_column (hp : p ∈ Ioc (1:ℝ) 9.411) (hx : 0 < x) {A B : Set (Fin m)}
    (hs : A ⊆ B) :
    0.118*Site.scaled p A x ≤ (∑ j ∈ A.toFinset,
      (0.4*Real.log (frac B / frac A) + Real.log (rank B j/frac B))) / m := by
  by_cases h : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [Site.scaled,dilation,strip,Cross.angle,tailLen,ω]
  obtain ⟨j,hj⟩ := h
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have ha : nz A := div_pos (Nat.cast_pos.mpr ((ncard_pos A.toFinite).mpr ⟨_,hj⟩)) hm
  have hb : nz B := div_pos (Nat.cast_pos.mpr ((ncard_pos B.toFinite).mpr ⟨_,hs hj⟩)) hm
  have hh : stretch x A ⊆ stretch x B := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_stretch.mp hy
    exact mem_stretch.mpr ⟨_,hs hi,hy⟩
  have hA := stretch_track hx ha
  have hB := stretch_track hx hb
  have hc := column_cost hp hA hB hh
  have hR := rank_bill hx ha hb hs
  have hE := div_nonneg (show 0 ≤ ∫ u in Ioo 0 1 \ stretch x B, tails (stretch x A) u from
    setIntegral_nonneg (measurableSet_Ioo.diff hB.meas) fun _ _ => measureReal_nonneg)
    (show 0 ≤ 1+tails (stretch x B) 1 from add_nonneg zero_le_one measureReal_nonneg)
  rw [stretch_volume hx,stretch_volume hx,nlen,nlen,div_div_div_cancel_right₀ hx.ne'] at hc
  have hle : frac A ≤ frac B := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (ncard_le_ncard hs)) hm.le
  have hq : 0 < frac A := ha
  have hz : 0 < frac B := hb
  have ht := entropy (v := frac A / frac B) ⟨div_pos hq hz,(div_le_one hz).mpr hle⟩
  rw [one_div,inv_div] at ht
  have hlog := Real.log_nonneg ((one_le_div hq).mpr hle)
  have hmain : 0.118*((frac B/x-frac A/x)*cap (frac A/frac B)) ≤
      frac A/x * (0.4*Real.log (frac B/frac A)) := by
    have hs1 := mul_le_mul_of_nonneg_left ht (div_pos hz hx).le
    rw [← mul_assoc,mul_sub,mul_one,show frac B / x * (frac A/frac B) = frac A/x by field_simp,
      ← mul_assoc, mul_left_comm (frac B/x),show frac B/x*(frac A/frac B) = frac A/x by field_simp] at hs1
    linarith only [hs1,mul_nonneg (div_pos hq hx).le hlog]
  have htot : 0.118*Cross.angle p (stretch x A) ≤
      frac A/x * (0.4*Real.log (frac B/frac A)) +
      ∑ i ∈ A.toFinset, wid m x * Real.log (rank B i/frac B) := by
    linarith only [hc,hmain,hR,hE]
  refine (show 0.118*Site.scaled p A x = x*(0.118*Cross.angle p (stretch x A)) by
    unfold Site.scaled stretch; ring).trans_le ((mul_le_mul_of_nonneg_left htot hx.le).trans_eq ?_)
  rw [show frac A/x = nlen x A from rfl,nlen_sum,Finset.sum_mul,← Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wid
  field_simp

end JointEntropy.Grid.PentProjection
