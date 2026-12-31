/-
SPDX-License-Identifier: Apache-2.0
The unrestricted inverse is attained at a unique positive-information slope.
-/
import GammaEdge

open Filter
open scoped Topology
noncomputable section
namespace DualClock

theorem boundary_attained {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, ratio t s = boundary t := by
  let c := (1:ℝ)/2
  have hc : c ∈ Set.Ioo (0:ℝ) 1 := ⟨by norm_num [c],by norm_num [c]⟩
  let B := ratio t c
  have hB : 0 < B := ratio_pos ht.le hc
  let a := min c (t/B)
  have ha : 0 < a := lt_min hc.1 (div_pos ht hB)
  have he : ∀ᶠ s in 𝓝[<] (1:ℝ), B < Λinf s := Λinf_large.eventually (eventually_gt_atTop B)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  let R := max b c
  have hR : R < 1 := max_lt (Set.mem_Iio.mp hb) hc.2
  have hmem : c ∈ Set.Icc a R := ⟨min_le_left _ _,le_max_right _ _⟩
  have hsub : Set.Icc a R ⊆ Set.Ioo (0:ℝ) 1 :=
    fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hR⟩
  have hr : ContinuousOn (ratio t) (Set.Icc a R) := by
    intro s hs
    exact ((continuousAt_const.add (Λinf_diff (hsub hs).2).continuousAt).div
      continuousAt_id (hsub hs).1.ne').continuousWithinAt
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨c,hmem⟩ hr
  have hle : ratio t s ≤ B := hmin hmem
  refine ⟨s,hsub hs,le_antisymm ?_ (boundary_le ht.le (hsub hs).1 (hsub hs).2)⟩
  apply le_csInf (candidates_ne _)
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ Set.Icc a R
  · exact hmin h
  refine hle.trans ((le_div_iff₀ hx.1).mpr ?_)
  rcases lt_or_ge x a with ha'|ha'
  · have hlt := (lt_div_iff₀ hB).mp (ha'.trans_le (min_le_right _ _))
    linarith only [hlt,Λinf_pos hx.1 hx.2]
  have hh : R < x := lt_of_not_ge (fun he => h ⟨ha',he⟩)
  have hh' : B < Λinf x := hb' ⟨(le_max_left _ _).trans_lt hh,hx.2⟩
  linarith only [hh',ht,mul_lt_mul_of_pos_left hx.2 hB]

theorem boundary_pos {t : ℝ} (ht : 0 < t) : 0 < boundary t := by
  obtain ⟨s,hs,he⟩ := boundary_attained ht
  exact (ratio_pos ht.le hs).trans_eq he

theorem affine_upper {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 1) :
    s*boundary t - Λinf s ≤ t := by
  rcases hs.1.eq_or_lt with he|hp
  · subst s
    simpa only [Λinf_zero,zero_mul,sub_zero] using ht
  have h := (le_div_iff₀' hp).mp (boundary_le ht hp hs.2)
  linarith only [h]

theorem inverse_eq {t : ℝ} (ht : 0 ≤ t) : J (boundary t) = t := by
  let S := {u | ∃ s ∈ Set.Ico (0:ℝ) 1, s*boundary t - Λinf s = u}
  have h1 : (0:ℝ) ∈ Set.Ico (0:ℝ) 1 := ⟨le_rfl,one_pos⟩
  have hm : 0 ∈ S := ⟨0,h1,by simp [Λinf_zero]⟩
  have hu : t ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact affine_upper ht hs
  have he : t ∈ S := by
    rcases ht.eq_or_lt with hz|hp
    · rwa [← hz]
    obtain ⟨s,hs,h⟩ := boundary_attained hp
    have hl := (div_eq_iff hs.1.ne').mp h
    exact ⟨s,⟨hs.1.le,hs.2⟩,by linarith only [hl]⟩
  exact le_antisymm (csSup_le ⟨_,hm⟩ hu) (le_csSup ⟨_,hu⟩ he)

theorem J_bound (v : ℝ) (hv : 0 ≤ v) :
    v ∈ upperBounds {u | ∃ s ∈ Set.Ico (0:ℝ) 1, s*v-Λinf s = u} := by
  rintro _ ⟨s,hs,rfl⟩
  rcases hs.1.eq_or_lt with he|hp
  · subst s
    simpa only [Λinf_zero,zero_mul,sub_zero] using hv
  exact (sub_le_self _ (Λinf_pos hp hs.2).le).trans (mul_le_of_le_one_left hv hs.2.le)

theorem inverse_unique {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) (hJ : J v = t) :
    v = boundary t := by
  have h : v ≤ boundary t := by
    apply le_csInf (candidates_ne _)
    rintro _ ⟨s,hs,rfl⟩
    have hc : s*v - Λinf s ≤ J v :=
      le_csSup ⟨_,J_bound v hv⟩ ⟨s,⟨hs.1.le,hs.2⟩,rfl⟩
    exact (le_div_iff₀' hs.1).mpr (by linarith only [hc,hJ])
  refine le_antisymm h ?_
  rcases ht.eq_or_lt with hz|hp
  · rw [← hz,boundary_zero]
    exact hv
  have hb := boundary_pos hp
  have hl : J v ≤ v / boundary t * t := by
    apply csSup_le
    · exact ⟨_,0,⟨le_rfl,one_pos⟩,rfl⟩
    rintro _ ⟨s,hs,rfl⟩
    have hg : 0 ≤ Λinf s := by
      rcases hs.1.eq_or_lt with he|hs'
      · rw [← he,Λinf_zero]
      · exact (Λinf_pos hs' hs.2).le
    have ha := mul_le_mul_of_nonneg_left (affine_upper ht hs) hv
    have hx := mul_le_mul_of_nonneg_right h hg
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith only [ha,hx]
  rw [hJ] at hl
  have hu : 1 ≤ v / boundary t := (mul_le_mul_iff_left₀ hp).mp (by rwa [one_mul])
  exact (one_le_div hb).mp hu

theorem slope_price_strict :
    StrictMonoOn (fun s => s*deriv Λinf s - Λinf s) (Set.Ioo (0:ℝ) 1) := by
  intro s hs r hr hsr
  have h := Λinf_strict.slope_lt_of_hasDerivAt hs.2 hr.2 hsr (Λinf_diff hr.2).hasDerivAt
  rw [slope_def_field,div_lt_iff₀ (sub_pos.mpr hsr)] at h
  have h' := Λinf_strict.strictMonoOn_deriv (fun _ h => Λinf_diff h) hs.2 hr.2 hsr
  dsimp only
  linarith only [h,mul_lt_mul_of_pos_left h' hs.1]

theorem positive_slope {t : ℝ} (ht : 0 < t) :
    ∃! s, s ∈ Set.Ioo (0:ℝ) 1 ∧ s*deriv Λinf s - Λinf s = t ∧
      boundary t = deriv Λinf s := by
  obtain ⟨s,hs,he⟩ := boundary_attained ht
  have ha := (div_eq_iff hs.1.ne').mp he
  have hmin : IsLocalMin (fun x => t + Λinf x - x*boundary t) s := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
    have hu := affine_upper ht.le (s := x) ⟨hx.1.le,hx.2⟩
    linarith only [hu,ha]
  have hd := hmin.hasDerivAt_eq_zero (((Λinf_diff hs.2).hasDerivAt.const_add t).fun_sub
    ((hasDerivAt_id' s).mul_const (boundary t)))
  have hv : boundary t = deriv Λinf s := by linarith only [hd]
  have hg : s*deriv Λinf s - Λinf s = t := by rw [← hv]; linarith only [ha]
  exact ⟨s,⟨hs,hg,hv⟩,fun _ h => slope_price_strict.injOn h.1 hs (h.2.1.trans hg.symm)⟩

end DualClock
