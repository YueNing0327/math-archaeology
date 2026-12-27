import JointEntropy.PentCreditQBound

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {x y s w m b : ℝ}
def drop (p h s : ℝ) := if h=0 then 0 else disc p (s/h^p)
def pm (p h x z : ℝ) := ordinary p x z * (1-drop p h (x^p+z^p))
def cut (p h x z : ℝ) := ordinary p x z * drop p h (x^p+z^p)
theorem disc_dec (r : Range p) (hs : 0 ≤ s) (ht : s ≤ t) : disc p t ≤ disc p s :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_right ht _) (neg_nonpos.mpr (gamma_pos r.one).le)
theorem disc_mem (r : Range p) (hs : 0 ≤ s) : disc p s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.rpow_nonneg (by positivity) _,Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hs)
    (neg_nonpos.mpr (gamma_pos r.one).le)⟩
theorem drop_mem (r : Range p) (hh : 0 ≤ h) (hs : 0 ≤ s) : drop p h s ∈ Icc (0:ℝ) 1 := by
  unfold drop; split
  · exact ⟨le_rfl,zero_le_one⟩
  · exact disc_mem r (div_nonneg hs (Real.rpow_nonneg hh _))
theorem demand_mem (r : Range p) (hh : 0 ≤ h) (hx : 0 < x) (hz : 0 ≤ z) :
    pm p h x z ∈ Icc (0:ℝ) 1 ∧ cut p h x z ∈ Icc (0:ℝ) 1 := by
  have hs : ordinary p x z ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold ordinary; positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩
  have he := drop_mem r hh (by positivity : 0 ≤ x^p+z^p)
  exact ⟨⟨mul_nonneg hs.1 (sub_nonneg.mpr he.2),(mul_le_of_le_one_right hs.1 (sub_le_self _ he.1)).trans hs.2⟩,
    ⟨mul_nonneg hs.1 he.1,(mul_le_of_le_one_right hs.1 he.2).trans hs.2⟩⟩
theorem pm_nice (r : Range p) (hh : 0 ≤ h) (w : ℝ) : Nice 1 w (pm p h) := by
  constructor
  · unfold Function.uncurry pm ordinary drop disc; by_cases he : h=0 <;> simp only [he,ite_true,ite_false] <;> fun_prop
  exact fun x hx z hz => (demand_mem r hh hx.1 hz.1.le).1
theorem cut_nice (r : Range p) (hh : 0 ≤ h) (w : ℝ) : Nice 1 w (cut p h) := by
  constructor
  · unfold Function.uncurry cut ordinary drop disc; by_cases he : h=0 <;> simp only [he,ite_true,ite_false] <;> fun_prop
  exact fun x hx z hz => (demand_mem r hh hx.1 hz.1.le).2
theorem pm_scaled (r : Range p) (hh : 0 ≤ h) (hw : 0 ≤ w) : Nice 1 1 (fun x y => pm p h x (w*y)) := by
  constructor
  · unfold Function.uncurry pm ordinary drop disc; by_cases he : h=0 <;> simp only [he,ite_true,ite_false] <;> fun_prop
  exact fun x hx y hy => (demand_mem r hh hx.1 (mul_nonneg hw hy.1.le)).1
theorem drop_mono (r : Range p) (hm : 0 ≤ m) (hh : m ≤ h) (hs : 0 ≤ s) : drop p m s ≤ drop p h s := by
  rcases hm.eq_or_lt with he|he
  · subst m; rw [drop,ite_eq_left rfl]; exact (drop_mem r hh hs).1
  have hp := zero_lt_one.trans r.one
  rw [drop,drop,ite_eq_right he.ne',ite_eq_right (he.trans_le hh).ne']
  exact disc_dec r (div_nonneg hs (Real.rpow_nonneg (hm.trans hh) _))
    (div_le_div_of_nonneg_left hs (Real.rpow_pos_of_pos he _) (Real.rpow_le_rpow hm hh hp.le))
theorem demand_dec (r : Range p) (hh : 0 ≤ h) (hs : 0 < s) (ht : s ≤ t) :
    (1-drop p h t)/t ≤ (1-drop p h s)/s := by
  rcases hh.eq_or_lt with he|he
  · subst h; simp only [drop,ite_true,sub_zero]; exact one_div_le_one_div_of_le hs ht
  rw [drop,drop,ite_eq_right he.ne',ite_eq_right he.ne']
  have hp := Real.rpow_pos_of_pos he p
  have ha := div_pos hs hp
  have hb := div_pos (hs.trans_le ht) hp
  have hl := (disc_convex r.one).secant_mono (mem_Ici.mpr (le_refl (0:ℝ)))
    (mem_Ici.mpr ha.le) (mem_Ici.mpr hb.le) ha.ne' hb.ne' (div_le_div_of_nonneg_right ht hp.le)
  rw [show disc p 0 = 1 by simp [disc],sub_zero,sub_zero,div_div_eq_mul_div,div_div_eq_mul_div] at hl
  rw [div_le_div_iff₀ hs (hs.trans_le ht)] at hl
  rw [div_le_div_iff₀ (hs.trans_le ht) hs]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl]
theorem pm_axis (r : Range p) (hm : 0 < m) (hh : m ≤ h) (hx : 0 < x) (hz : 0 ≤ z) :
    pm p h x z ≤ 1-kernel p (gamma p) (x/m) := by
  have hp := zero_lt_one.trans r.one
  have hx1 := Real.rpow_pos_of_pos hx p
  have hs := le_add_of_nonneg_right (Real.rpow_nonneg hz p) (a := x^p)
  have ht := (demand_dec r (hm.le.trans hh) hx1 hs).trans
    (div_le_div_of_nonneg_right (sub_le_sub_left (drop_mono r hm.le hh hx1.le) 1) hx1.le)
  conv_rhs at ht => rw [drop,ite_eq_right hm.ne']
  rw [pm,ordinary,kernel,abs_of_pos (div_pos hx hm),Real.div_rpow hx.le hm.le]
  have he := mul_le_mul_of_nonneg_left ht hx1.le
  rw [mul_div_cancel₀ _ hx1.ne'] at he
  rw [div_mul_eq_mul_div,mul_div_assoc]; exact he
end JointEntropy.PentCredit
