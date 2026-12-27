import JointEntropy.PentWallVirtual
import JointEntropy.MinAxisGood
import JointEntropy.SiteRealFence
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open MinAxis JointEntropy.Cross
variable {m d : ℕ} {p t : ℝ}
def left [NeZero m] (X : Set (Fin m)) :=
  if h : bad X then edgeTop (fence_join_left h).choose else 0
variable [NeZero m]
theorem left_nonneg (X : Set (Fin m)) : 0 ≤ left X := by
  unfold left; split
  · unfold edgeTop; positivity
  · exact le_rfl
theorem before {X : Set (Fin m)} {i k : Fin m} (hi : i ∉ X) (hk : k ∈ X) (hik : i < k) :
    edgeTop i ≤ left X := by
  have h : bad X := by by_contra hh; exact hi (good_lower hh hik.le hk)
  rw [left,dite_eq_left h]
  exact div_le_div_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr
    (Fin.le_def.mp ((fence_join_left h).choose_spec.2.2.1 i k hi hk hik))) _) (Nat.cast_nonneg m)
omit [NeZero m] in
private theorem kernel_physical (p : ℝ) (I : Set ℝ) (hI : MeasurableSet I) (ht : 0 < t) :
    t * angle p (dilation t⁻¹ I) =
      ∫ x in Ioo 0 t \ I, ω p (volume.real (I ∩ Ioo x t) / t) := by
  have hd : dilation t (Ioo 0 1 \ dilation t⁻¹ I) = Ioo 0 t \ I := by
    ext x
    simp only [dilation, mem_ofPred_eq, Set.mem_sdiff, mem_Ioo, div_pos_iff_of_pos_right ht,
      div_lt_one ht, div_inv_eq_mul, div_mul_cancel₀ _ ht.ne']
  rw [angle, ← integral_resize ht, hd]
  refine setIntegral_congr_fun (measurableSet_Ioo.diff hI) fun x _ => ?_
  have he : dilation t⁻¹ I ∩ Ioo (x/t) 1 = dilation t⁻¹ (I ∩ Ioo x t) := by
    ext y
    simp only [dilation, mem_inter_iff, mem_ofPred_eq, mem_Ioo, div_inv_eq_mul,
      div_lt_iff₀ ht]
    exact and_congr_right fun _ => and_congr_right fun _ => by
      simpa using (show y*t < 1*t ↔ y < 1 from mul_lt_mul_iff_left₀ ht).symm
  rw [tailLen, he, dilate_volume (inv_pos.mpr ht), div_eq_inv_mul]
theorem scaled_holes (hp : 1 < p) (X : Set (Fin m)) (ht : t ∈ Ioc (0:ℝ) 1) :
    Site.scaled p X t ≤ gamma p * left X := by
  let D := Ioo 0 t \ strip X
  have hm : MeasurableSet D := measurableSet_Ioo.diff (strip_measurable X)
  let f := fun x => ω p (volume.real (strip X ∩ Ioo x t) / t)
  have he : Site.scaled p X t = ∫ x in D, f x := kernel_physical p _ (strip_measurable _) ht.1
  have hp0 := zero_lt_one.trans hp
  have hb (x : ℝ) (hx : x ∈ D) : f x ∈ Icc 0 (gamma p) := by
    have h : volume.real (strip X ∩ Ioo x t) / t ≤ 1 := by
      apply (div_le_one ht.1).mpr
      have hsub : strip X ∩ Ioo x t ⊆ Ioo 0 t := inter_subset_right.trans (Ioo_subset_Ioo_left hx.1.1.le)
      simpa only [Real.volume_real_Ioo_of_le ht.1.le,sub_zero] using measureReal_mono (μ := volume) hsub measure_Ioo_lt_top.ne
    have h0 := sub_nonneg.mpr h
    exact ⟨mul_nonneg (gamma_pos hp).le (sub_nonneg.mpr (Real.rpow_le_one h0
      (sub_le_self _ (div_nonneg measureReal_nonneg ht.1.le)) hp0.le)),
      mul_le_of_le_one_right (gamma_pos hp).le (sub_le_self _ (Real.rpow_nonneg h0 _))⟩
  have hu : strip (univ : Set (Fin m)) =ᵐ[volume] Ioo (0:ℝ) 1 := by
    have hfrac : frac (univ : Set (Fin m)) = 1 := by simp [frac]
    simpa only [hfrac] using strip_lower (isLowerSet_univ (α := Fin m))
  have hv : IntegrableOn (fun _ => gamma p) (Ioo 0 (left X)) := integrableOn_const measure_Ioo_lt_top.ne
  have hi := hv.integrable_indicator measurableSet_Ioo
  rw [he,← integral_indicator hm]
  refine le_trans (b := ∫ x, (Ioo 0 (left X)).indicator (fun _ => gamma p) x) ?_ ?_
  · refine integral_mono_of_nonneg (.of_forall (indicator_nonneg (fun x hx => (hb x hx).1))) hi ?_
    filter_upwards [hu] with x hx
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      by_cases hl : x ∈ Ioo 0 (left X)
      · rw [indicator_of_mem hl]; exact (hb x h).2
      rw [indicator_of_notMem hl]
      obtain ⟨i,_,hi⟩ := mem_strip.mp (hx.mpr ⟨h.1.1,h.1.2.trans_le ht.2⟩)
      have hix : i ∉ X := fun he => h.2 (mem_strip.mpr ⟨i,he,hi⟩)
      have hE : strip X ∩ Ioo x t = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun y hy => ?_
        obtain ⟨k,hk,hyk⟩ := mem_strip.mp hy.1
        rcases lt_trichotomy i k with hik|hik|hik
        · exact hl ⟨h.1.1,hi.2.trans_le (before hix hk hik)⟩
        · exact hix (hik.symm ▸ hk)
        have hkx : edgeTop k ≤ (i.val:ℝ)/m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Fin.lt_def.mp hik) (Nat.cast_nonneg m)
        exact hy.2.1.not_ge ((hyk.2.trans_le hkx).trans hi.1).le
      simp [f,ω,hE]
    rw [indicator_of_notMem h]
    exact indicator_nonneg (s := Ioo 0 (left X)) (fun _ _ => (gamma_pos hp).le) x
  · rw [integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo_of_le (left_nonneg X),
      sub_zero,smul_eq_mul,mul_comm]
end JointEntropy.Grid.PentWall
