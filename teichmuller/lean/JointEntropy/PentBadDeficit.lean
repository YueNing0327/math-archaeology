import JointEntropy.PentBadAngle

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
variable {v s e : ℝ}

def deficit (p t e v : ℝ) := (1-t)*(1.001*ω p v) - (v+e)*log ((1+e)/(t+e))

theorem deficit_mono (ht : t ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t)
    (ha : 0 ≤ a) (he : a ≤ e) (hs : 0 < t+a) : deficit p t e v ≤ deficit p t a v := by
  have ht₁ : 0 < t+e := by linarith
  have hr := log_le_sub_one_of_pos (show 0 < ((1+a)/(t+a))/((1+e)/(t+e)) by
    have : 0 ≤ e := ha.trans he; positivity)
  have he₁ := ha.trans he
  rw [log_div (by positivity) (by positivity),show (1+a)/(t+a)/((1+e)/(t+e)) = (1+a)*(t+e)/((t+a)*(1+e)) by field_simp,div_sub_one (by positivity),
    show (1+a)*(t+e)-(t+a)*(1+e) = (e-a)*(1-t) by ring] at hr
  have hr₁ := mul_le_mul_of_nonneg_left hr (add_nonneg hv.1 ha)
  have hr₂ := mul_le_mul_of_nonneg_right (add_le_add hv.2 (le_refl a))
    (div_nonneg (mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr ht.2)) (by positivity : 0 ≤ (t+a)*(1+e)))
  have heq : (t+a)*((e-a)*(1-t)/((t+a)*(1+e))) = (e-a)*((1-t)/(1+e)) := by field_simp
  rw [heq] at hr₂
  have hl := one_sub_inv_le_log_of_pos (show 0 < (1+e)/(t+e) by positivity)
  rw [inv_div,one_sub_div (by positivity),show 1+e-(t+e) = 1-t by ring] at hl
  unfold deficit
  linarith only [hr₁,hr₂,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr he)]

theorem deficit_le (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e) (hs : 0 < t+e) :
    deficit p t e v ≤ 9*(t+e) ∧ deficit p t e v ≤ 0.59*(1-t) ∧ deficit p t e v ≤ 0.325 := by
  obtain ⟨ha,hb,hc⟩ := angle_bounds hp (show v ∈ Icc (0:ℝ) 1 from ⟨hv.1,hv.2.trans ht.2⟩)
  have h₀ := log_nonneg ((one_le_div hs).mpr (add_le_add ht.2 le_rfl))
  have hl := one_sub_inv_le_log_of_pos (show 0 < (1+e)/(t+e) by positivity)
  rw [inv_div,one_sub_div (by positivity),show 1+e-(t+e) = 1-t by ring] at hl
  have hx := mul_le_mul_of_nonneg_left hl (add_nonneg hv.1 he)
  have hh : v*(1-t) ≤ (v+e)*((1-t)/(1+e)) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (mul_nonneg he (sub_nonneg.mpr ht.2)) (sub_nonneg.mpr (hv.2.trans ht.2))]
  refine ⟨?_,?_,?_⟩
  · unfold deficit
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),mul_nonneg ht.1 hv.1,
      mul_nonneg (add_nonneg hv.1 he) h₀,he,hv.2]
  · unfold deficit; linarith only [hh,hx,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2)]
  rcases ht.1.eq_or_lt with h|h
  · unfold deficit; linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2),mul_nonneg ht.1 hv.1,
      mul_nonneg (add_nonneg hv.1 he) h₀,h,hv.2]
  refine (deficit_mono ht hv le_rfl he (by simpa using h)).trans ?_
  simpa [deficit,sub_eq_add_neg] using hc t ⟨h,ht.2⟩

theorem deficit_large (hp : p ∈ Ioc (1:ℝ) 9.411) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) t) (hs : 1 ≤ t+e) : deficit p t e v ≤ 0.175 := by
  let d := 1-t
  have hd : 0 ≤ d := sub_nonneg.mpr ht.2
  have h₁ : t+d = 1 := by unfold d;ring
  refine (deficit_mono ht hv hd (by unfold d;linarith) (by rw [h₁]; norm_num)).trans ?_
  have hh := (angle_bounds hp (show v ∈ Icc (0:ℝ) 1 from ⟨hv.1,hv.2.trans ht.2⟩)).2.1
  have hl : d-d^2/2 ≤ log (1+d) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ)/(1+d) by positivity)
    have ht₀ := quad_log (show 1/(1+d) ∈ Ioc (0:ℝ) 1 from ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩)
    rw [one_div,log_inv,neg_neg] at ht₀
    refine le_trans ?_ ht₀
    field_simp
    nlinarith only [pow_nonneg hd 3,pow_nonneg hd 4]
  rw [deficit,h₁,div_one]
  change d*_ - _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hh hd,mul_le_mul_of_nonneg_left hl (add_nonneg hv.1 hd),
    mul_le_mul_of_nonneg_right (show v+d ≤ 1 by linarith only [h₁,hv.2]) (sq_nonneg d),sq_nonneg (d-0.59)]

end JointEntropy.Grid.PentProjection
