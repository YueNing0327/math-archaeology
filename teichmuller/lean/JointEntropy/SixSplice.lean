import JointEntropy.PositivePrice

/-! The polynomial and quadratic pieces of six-normal.md §2. -/
noncomputable section
namespace JointEntropy

def sixK₁ : ℝ := (0.535-0.29)^2 /
  (2*(0.35/3-0.06/4-0.535+4*((1+0.535)*Real.log (1+0.535)-0.535)))

def sixA : ℝ := 1 + (0.535-0.29)/sixK₁

def sixB0 (t : ℝ) := 0.35*t^3/3 - 0.06*t^4/4

def sixB1 (t : ℝ) := 0.35/3 - 0.06/4 + 0.29*(t-1) + sixK₁*(t-1)^2/2

def sixB2 (t : ℝ) := 0.535*t - 4*((1+0.535)*Real.log (1+0.535) - 0.535)

/-- Five terms of the odd logarithm series and an explicit remainder. -/
theorem six_log_bounds : Real.log (1+0.535) ∈ Set.Ioo (0.428530:ℝ) 0.428531 := by
  have h := Real.sum_range_sub_log_div_le (x := 107/507) (by norm_num) 5
  rw [show ((1+107/507)/(1-107/507):ℝ) = 1+0.535 by norm_num] at h
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ] at h ⊢
  constructor <;> linarith only [h.1, h.2]

private theorem six_denom_pos :
    0 < (2*(0.35/3-0.06/4-0.535+4*((1+0.535)*Real.log (1+0.535)-0.535))) := by
  linarith only [six_log_bounds.1]

theorem sixK_bounds : sixK₁ ∈ Set.Ioo (0.518:ℝ) 0.52 := by
  rw [sixK₁, Set.mem_Ioo, lt_div_iff₀ six_denom_pos, div_lt_iff₀ six_denom_pos]
  constructor <;> linarith only [six_log_bounds.1, six_log_bounds.2]

theorem sixK_pos : 0 < sixK₁ := lt_trans (by norm_num) sixK_bounds.1

theorem sixA_bounds : sixA ∈ Set.Ioo (1:ℝ) 1.475 := by
  rw [sixA, Set.mem_Ioo]
  refine ⟨lt_add_of_pos_right _ (div_pos (by norm_num) sixK_pos), ?_⟩
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ sixK_pos]
  linarith only [sixK_bounds.1]

theorem sixA_lt_line : sixA < 4*Real.log (1+0.535) := by
  linarith only [sixA_bounds.2, six_log_bounds.1]

theorem sixSlope_join : 0.29+sixK₁*(sixA-1) = 0.535 := by
  rw [sixA, add_sub_cancel_left, mul_div_cancel₀ _ sixK_pos.ne']
  norm_num

theorem sixB_join : sixB1 sixA = sixB2 sixA := by
  have heq := (div_eq_iff six_denom_pos.ne').mp (show
    (0.535-0.29)^2 / (2*(0.35/3-0.06/4-0.535+4*((1+0.535)*Real.log (1+0.535)-0.535))) =
      sixK₁ by rfl)
  rw [sixB1, sixB2, sixA]
  have hk := sixK_pos
  field_simp
  linarith only [heq]

theorem sixB_initial_join : sixB0 1 = sixB1 1 := by norm_num [sixB0, sixB1]

theorem sixB0_deriv (t : ℝ) : HasDerivAt sixB0 (0.35*t^2-0.06*t^3) t := by
  unfold sixB0
  convert ((((hasDerivAt_id' t).pow 3).const_mul 0.35).div_const 3).sub
    ((((hasDerivAt_id' t).pow 4).const_mul 0.06).div_const 4) using 1
  ring

theorem sixB1_deriv (t : ℝ) : HasDerivAt sixB1 (0.29+sixK₁*(t-1)) t := by
  have ht := (hasDerivAt_id' t).sub_const 1
  unfold sixB1
  convert (((ht.const_mul 0.29).const_add (0.35/3-0.06/4)).add
    (((ht.pow 2).const_mul sixK₁).div_const 2)) using 1
  ring

theorem sixB2_deriv (t : ℝ) : HasDerivAt sixB2 0.535 t := by
  unfold sixB2
  simpa only [mul_one] using! ((hasDerivAt_id' t).const_mul 0.535).sub_const
    (4*((1+0.535)*Real.log (1+0.535) - 0.535))

theorem sixB0_slope_deriv (t : ℝ) :
    HasDerivAt (fun x : ℝ => 0.35*x^2-0.06*x^3) (0.70*t-0.18*t^2) t := by
  convert (((hasDerivAt_id' t).pow 2).const_mul 0.35).sub
    (((hasDerivAt_id' t).pow 3).const_mul 0.06) using 1
  ring

theorem sixB0_curvature {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0.70*t-0.18*t^2 ∈ Set.Icc (0:ℝ) 0.52 := by
  constructor
  · nlinarith [ht.1, ht.2]
  · nlinarith [ht.1, ht.2, sq_nonneg (t-1)]

theorem sixB0_convex : ConvexOn ℝ (Set.Icc 0 1) sixB0 := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (fun x _ => (sixB0_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (sixB0_deriv x).hasDerivWithinAt)
    (fun x _ => (sixB0_slope_deriv x).hasDerivWithinAt)
  exact fun _ hx => (sixB0_curvature (interior_subset hx)).1

theorem sixB1_convex : ConvexOn ℝ Set.univ sixB1 := by
  apply Monotone.convexOn_univ_of_deriv (fun t => (sixB1_deriv t).differentiableAt)
  intro x y hxy
  rw [(sixB1_deriv x).deriv, (sixB1_deriv y).deriv]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hxy le_rfl) sixK_pos.le)

/-- Adjacent secants suffice for the gluing step. When a secant crosses k,
split it at k and use the common tangent to order the two pieces. -/
private theorem convex_glue_aux {f g : ℝ → ℝ} {m k : ℝ} {D T : Set ℝ}
    (hD : Convex ℝ D) (hT : ∀ x ∈ D, x ≤ k → x ∈ T) (hk : k ∈ T)
    (hleft : ConvexOn ℝ T f) (hright : ConvexOn ℝ (Set.Ici k) g)
    (hjoin : f k = g k) (hdf : HasDerivWithinAt f m T k)
    (hdg : HasDerivWithinAt g m (Set.Ici k) k) :
    ConvexOn ℝ D (fun t => if t ≤ k then f t else g t) := by
  have hcross {x z : ℝ} (hx : x ∈ D) (hxk : x < k) (hkz : k < z) :
      (f k-f x)/(k-x) ≤ (g z-g k)/(z-k) := by
    rw [← slope_def_field, ← slope_def_field]
    exact (hleft.slope_le_of_hasDerivWithinAt (hT x hx hxk.le) hk hxk hdf).trans
      (hright.le_slope_of_hasDerivWithinAt Set.self_mem_Ici hkz.le hkz hdg)
  refine convexOn_of_slope_mono_adjacent hD ?_
  intro x y z hx hz hxy hyz
  rcases le_or_gt z k with hzk | hkz
  · rw [ite_eq_left hzk, ite_eq_left (hyz.le.trans hzk),
      ite_eq_left (hxy.le.trans (hyz.le.trans hzk))]
    exact hleft.slope_mono_adjacent (hT x hx ((hxy.trans hyz).le.trans hzk)) (hT z hz hzk) hxy hyz
  rw [ite_eq_right (not_le.mpr hkz)]
  rcases le_or_gt k x with hkx | hxk
  · have he : (if x ≤ k then f x else g x) = g x := by
      rcases hkx.eq_or_lt with rfl | h
      · exact (ite_eq_left le_rfl).trans hjoin
      exact ite_eq_right (not_le.mpr h)
    rw [he, ite_eq_right (not_le.mpr (hkx.trans_lt hxy))]
    exact hright.slope_mono_adjacent hkx hkz.le hxy hyz
  rw [ite_eq_left hxk.le]
  rcases lt_trichotomy y k with hyk | rfl | hky
  · rw [ite_eq_left hyk.le, le_div_iff₀ (sub_pos.mpr hyz)]
    have hy := hD.ordConnected.out hx hz (show y ∈ Set.Icc x z from ⟨hxy.le, hyz.le⟩)
    have h₁ := hleft.slope_mono_adjacent (hT x hx hxk.le) hk hxy hyk
    have h₂ := h₁.trans (hcross hy hyk hkz)
    linarith only [hjoin, (le_div_iff₀ (sub_pos.mpr hyk)).mp h₁,
      (le_div_iff₀ (sub_pos.mpr hkz)).mp h₂]
  · rw [ite_eq_left le_rfl, hjoin]
    simpa only [hjoin] using hcross hx hxk hkz
  · rw [ite_eq_right (not_le.mpr hky), div_le_iff₀ (sub_pos.mpr hxy)]
    have h₁ := hright.slope_mono_adjacent Set.self_mem_Ici hkz.le hky hyz
    have h₂ := (hcross hx hxk hky).trans h₁
    linarith only [hjoin, (div_le_iff₀ (sub_pos.mpr hky)).mp h₁,
      (div_le_iff₀ (sub_pos.mpr hxk)).mp h₂]

theorem convex_glue_right {f g : ℝ → ℝ} {m k : ℝ}
    (hleft : ConvexOn ℝ (Set.Iic k) f) (hright : ConvexOn ℝ (Set.Ici k) g)
    (hjoin : f k = g k) (hdf : HasDerivWithinAt f m (Set.Iic k) k)
    (hdg : HasDerivWithinAt g m (Set.Ici k) k) :
    ConvexOn ℝ Set.univ (fun t => if t ≤ k then f t else g t) :=
  convex_glue_aux convex_univ (fun _ _ h => h) Set.self_mem_Iic hleft hright hjoin hdf hdg

theorem convex_glue_Ici {f g : ℝ → ℝ} {m k l : ℝ} (hlk : l < k)
    (hleft : ConvexOn ℝ (Set.Icc l k) f) (hright : ConvexOn ℝ (Set.Ici k) g)
    (hjoin : f k = g k) (hdf : HasDerivAt f m k) (hdg : HasDerivAt g m k) :
    ConvexOn ℝ (Set.Ici l) (fun t => if t ≤ k then f t else g t) :=
  convex_glue_aux (T := Set.Icc l k) (convex_Ici _) (fun _ hx hxk => ⟨hx, hxk⟩) ⟨hlk.le, le_rfl⟩
    hleft hright hjoin hdf.hasDerivWithinAt hdg.hasDerivWithinAt

/-- A piecewise price with matching value and first derivative at k is
differentiable there as well as on each open side. -/
theorem hasDerivAt_glue_le {f g f' g' : ℝ → ℝ} {k : ℝ}
    (hjoin : f k = g k) (hslope : f' k = g' k)
    (hdf : ∀ t, HasDerivAt f (f' t) t) (hdg : ∀ t, HasDerivAt g (g' t) t) (t : ℝ) :
    HasDerivAt (fun x => if x ≤ k then f x else g x) (if t ≤ k then f' t else g' t) t := by
  rcases lt_trichotomy t k with h | rfl | h
  · rw [ite_eq_left h.le]
    refine (hdf t).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with x hx using ite_eq_left (le_of_lt hx)
  · rw [ite_eq_left le_rfl, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ioi (a := t)]
    apply HasDerivWithinAt.union
    · exact (hdf t).hasDerivWithinAt.congr (fun _ hx => ite_eq_left hx) (ite_eq_left le_rfl)
    · rw [hslope]
      exact (hdg t).hasDerivWithinAt.congr (fun _ hx => ite_eq_right (not_le.mpr hx))
        ((ite_eq_left le_rfl).trans hjoin)
  · rw [ite_eq_right (not_le.mpr h)]
    refine (hdg t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with x hx using ite_eq_right (not_le.mpr hx)

end JointEntropy

