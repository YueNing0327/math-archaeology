import JointEntropy.PentCreditBaseline

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {x w m : ℝ} {f g : ℝ → ℝ → ℝ}
def qm (p h x z : ℝ) := marg p (h^p+z^p) x
def normPlane (w : ℝ) (f : ℝ → ℝ → ℝ) := plane 1 1 (fun x y => f x (w*y))
theorem norm_eq (hw : 0 < w) (f : ℝ → ℝ → ℝ) : normPlane w f = plane 1 w f / w := by
  unfold normPlane plane; simp_rw [seg_scale hw (f := f _),integral_div]
theorem plane_const (f : ℝ → ℝ) : plane 1 1 (fun x _ => f x) = ∫ x in posI 1, f x := by
  simp [plane,posI,Real.volume_real_Ioo]
theorem Nice.diff (hf : Nice 1 w f) (hg : Nice 1 w g)
    (hle : ∀ x ∈ posI 1, ∀ z ∈ posI w, g x z ≤ f x z) : Nice 1 w (fun x z => f x z - g x z) := by
  refine ⟨hf.meas.sub hg.meas,fun x hx z hz => ⟨sub_nonneg.mpr (hle x hx z hz),?_⟩⟩
  exact (sub_le_self _ (hg.bd x hx z hz).1).trans (hf.bd x hx z hz).2
theorem qm_nice (r : Range p) (hh : 0 ≤ h) (w : ℝ) : Nice 1 w (qm p h) := by
  constructor
  · unfold Function.uncurry qm marg; fun_prop
  exact fun x hx z hz => marg_point r hx (add_nonneg (Real.rpow_nonneg hh _) (Real.rpow_nonneg hz.1.le _))
theorem marg_dec (r : Range p) (hx : 0 < x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    marg p b x ≤ marg p a x := by
  have hp := zero_lt_one.trans r.one
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add_left hab _) (neg_nonpos.mpr (gamma_pos r.one).le)) (by positivity)
theorem qm_scaled (r : Range p) (hh : 0 ≤ h) (hw : 0 ≤ w) : Nice 1 1 (fun x y => qm p h x (w*y)) := by
  constructor
  · unfold Function.uncurry qm marg; fun_prop
  intro x hx y hy
  exact marg_point r hx (add_nonneg (Real.rpow_nonneg hh _) (Real.rpow_nonneg (mul_nonneg hw hy.1.le) _))
theorem axis_up (r : Range p) (hm : 0 ≤ m) (hu : m ≤ 1) :
    axis p m ≤ 0.5-0.52*m^2+0.152*m^7 := by
  have hp := zero_lt_one.trans r.one
  rcases hm.eq_or_lt with he|he
  · subst m
    have hz : axis p 0 = ∫ x in (0:ℝ)..1, x := by
      rw [axis,←seg_eq zero_le_one,←seg_eq zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      rw [marg_eq r hx.1 le_rfl,zero_div,kernel,abs_zero,Real.zero_rpow hp.ne',add_zero,Real.one_rpow,mul_one]
    rw [hz,integral_id]; norm_num
  have ht := Real.rpow_le_rpow_of_exponent_ge he hu (show ((7:ℕ):ℝ) ≤ p by norm_num; linarith only [r.lo])
  rw [Real.rpow_natCast] at ht
  linarith only [ht,(axis_bounds r he hu).2,sq_nonneg m]
theorem qm_axis (r : Range p) (hh : 0 ≤ h) (hw : 0 ≤ w) (hm : 0 ≤ m) (hl : m ≤ h) :
    normPlane w (qm p h) ≤ axis p m := by
  have hn : Nice 1 1 (fun x _ => marg p (m^p) x) := by
    constructor
    · unfold Function.uncurry marg; fun_prop
    exact fun x hx _ _ => marg_point r hx (Real.rpow_nonneg hm _)
  rw [axis,← seg_eq zero_le_one,← plane_const]
  exact (qm_scaled r hh hw).mono hn fun x hx y hy => marg_dec r hx.1 (Real.rpow_nonneg hm _)
    ((Real.rpow_le_rpow hm hl (zero_lt_one.trans r.one).le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (mul_nonneg hw hy.1.le) _)))
theorem correction (r : Range p) (hh : 0 ≤ h) (_hw : 0 < w)
    (hm : 0 ≤ m) (hl : m ≤ h) (hu : m ≤ 1) (hv : m ≤ w) :
    (0.342-0.152*m^5)*m^3 ≤ plane 1 w (fun x z => marg p (z^p) x)-plane 1 w (qm p h) := by
  have hn := marg_nice r w
  have hi := qm_nice r hh w
  have hd := hn.diff hi (fun x hx z hz => marg_dec r hx.1 (Real.rpow_nonneg hz.1.le _)
    (le_add_of_nonneg_left (Real.rpow_nonneg hh _)))
  rw [←hn.sub hi]
  refine le_trans ?_ (hd.restrict le_rfl hv)
  rw [(hd.short le_rfl hv).swap]
  let G := tri (0.52*m^2-0.152*m^7) (-0.531) 0 0 2 0
  have he : (∫ z in (0:ℝ)..m, G z) ≤ plane m 1 (fun z x => marg p (z^p) x - qm p h x z) := by
    rw [←seg_eq hm]
    refine setIntegral_mono_on ((tri_cont _ _ _ _ _ _).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hd.short le_rfl hv).int.integral_prod_right measurableSet_Ioo ?_
    intro z hz
    have hmp := hz.1.trans hz.2
    have hm1 : IntegrableOn (marg p (m^p)) (posI 1) := (marg_cont r (Real.rpow_pos_of_pos hmp p)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hz1 : IntegrableOn (marg p (z^p)) (posI 1) := (marg_cont r (Real.rpow_pos_of_pos hz.1 p)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hs : Nice w 1 (fun z x => qm p h x z) := ⟨hi.meas.comp measurable_swap,fun z hz x hx => hi.bd x hx z hz⟩
    have hz2 := hs.line (show z ∈ posI w from ⟨hz.1,hz.2.trans_le hv⟩)
    have hle := setIntegral_mono_on hz2 hm1 measurableSet_Ioo (fun x hx => marg_dec r hx.1
      (Real.rpow_nonneg hm _) ((Real.rpow_le_rpow hm hl (zero_lt_one.trans r.one).le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hz.1.le _))))
    rw [integral_sub hz1 hz2,seg_eq zero_le_one]
    rw [seg_eq zero_le_one (f := marg p (m^p))] at hle
    change _ ≤ axis p m at hle
    change G z ≤ axis p z - _
    unfold G tri; rw [pow_zero]; linarith only [hle,axis_up r hm hu,(axis_bounds r hz.1 (hz.2.le.trans hu)).1]
  refine le_trans ?_ he
  unfold G; rw [tri_int]; push_cast; linarith only [pow_nonneg hm 3]
theorem Q_bound (r : Range p) (hh : 0 ≤ h) (hw : 0 ≤ w) : normPlane w (qm p h) ≤ Q h w := by
  have hn := le_min hh zero_le_one
  have ha := (qm_axis r hh hw hn (min_le_left _ _)).trans (axis_up r hn (min_le_right _ _))
  unfold Q; dsimp only; split
  · exact ha
  next he =>
    have hp := hw.lt_of_ne (Ne.symm he)
    refine le_min ha ?_
    have hs := correction r hh hp (le_min hn hw) ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
    rw [norm_eq hp,le_sub_iff_add_le,←add_div,div_le_iff₀ hp]
    have h0 := mass_base r hp; unfold baseMass at h0; linarith only [hs,h0]
end JointEntropy.PentCredit
