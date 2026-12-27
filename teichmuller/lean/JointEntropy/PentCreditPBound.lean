import JointEntropy.PentCreditSquare

noncomputable section
namespace JointEntropy.PentCredit
open Set JointEntropy.Grid MeasureTheory
set_option maxHeartbeats 800000
variable {p h w x z m l a : ℝ}

theorem demand_axis (r : Range p) (hm : 0 < m) (hh : m ≤ h) (hu : m ≤ 0.5) (hw : 0 ≤ w) :
    normPlane w (pm p h) ≤ 1-0.98*m := by
  have hb : m/(2/3) ≤ 1 := by linarith
  have hi : IntegrableOn (slice p m) (posI 1) :=
    (slice_cont r m).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht := (slice_int r hm (by norm_num : (0:ℝ) < 2/3) le_rfl).trans
    (setIntegral_mono_set hi (Filter.Eventually.of_forall fun y => (slice_mem r m y).1)
      (Filter.Eventually.of_forall (Ioo_subset_Ioo_right hb)))
  have hn : Nice 1 1 (fun x _ => 1-slice p m x) := by
    refine ⟨(continuous_const.sub ((slice_cont r m).comp continuous_fst)).measurable,fun x _ _ _ => ?_⟩
    exact ⟨sub_nonneg.mpr (slice_mem r m x).2,sub_le_self _ (slice_mem r m x).1⟩
  refine ((pm_scaled r (hm.le.trans hh) hw).mono hn (fun _ hx _ hz =>
    pm_axis r hm hh hx.1 (mul_nonneg hw hz.1.le))).trans ?_
  rw [plane_const,integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hi,
    setIntegral_const,smul_eq_mul,show volume.real (posI 1) = 1 by simp [posI,Real.volume_real_Ioo]]
  linarith only [ht,hm]

theorem P_bound (r : Range p) (hh : 0 ≤ h) (hw : 0 ≤ w) : normPlane w (pm p h) ≤ P h w := by
  have ha : normPlane w (pm p h) ≤ 1-0.98*min h 0.5 := by
    rcases hh.eq_or_lt with e|e
    · subst h
      have hn : Nice 1 1 (fun _ _ => 1) := ⟨measurable_const,fun _ _ _ _ => ⟨zero_le_one,le_rfl⟩⟩
      refine ((pm_scaled r le_rfl hw).mono hn (fun x hx y hy => (pm_scaled r le_rfl hw).bd x hx y hy |>.2)).trans ?_
      norm_num [plane,posI,Real.volume_real_Ioo]
    exact demand_axis r (lt_min e (by norm_num)) (min_le_left _ _) (min_le_right _ _) hw
  unfold P; dsimp only; split
  · exact ha
  next he =>
    have hw₀ := hw.lt_of_ne (Ne.symm he)
    refine le_min ha ?_
    let t := min (min h 0.65) (0.65*w)
    have ht : 0.53*t^2 ≤ plane 1 w (cut p h) := by
      rcases hh.eq_or_lt with e|e
      · subst h
        have h₀ : t = 0 := by unfold t; rw [min_eq_left (by norm_num : (0:ℝ) ≤ 0.65),min_eq_left (by positivity)]
        rw [h₀]; norm_num
        exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx =>
          setIntegral_nonneg measurableSet_Ioo fun _ hz => ((cut_nice r le_rfl w).bd _ hx _ hz).1)
      have h₁ : t ≤ 0.65 := (min_le_left _ _).trans (min_le_right _ _)
      have h₂ : t ≤ 0.65*w := min_le_right _ _
      exact cut_square r hh (lt_min (lt_min e (by norm_num)) (by positivity))
        ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
        (by linarith)
    have eq : plane 1 w (pm p h) = plane 1 w (ordinary p) - plane 1 w (cut p h) := by
      rw [← (ord_nice p 1 w).sub (cut_nice r hh w)]
      congr 1; funext x z; unfold pm cut; ring
    rw [norm_eq hw₀,eq,le_sub_iff_add_le,← add_div,div_le_iff₀ hw₀]
    have hs := share_base r hw₀
    unfold baseShare at hs
    unfold t at ht
    linarith only [ht,hs]

end JointEntropy.PentCredit
