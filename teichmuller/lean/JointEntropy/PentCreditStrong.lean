import JointEntropy.PentCreditAngleArea
import JointEntropy.MergeMeanBase

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {d : ℕ} {c : Pt (d+1)}
theorem small_ratio (r : Range p) (hc : 0 ≤ c) (i : Fin (d+1))
    (hh : 0 < h) (hs : h ≤ 0.53) (he : c i = (1/h)^p) :
    gamma p * qHat p c i ≤ 0.7 * qMean p c i := by
  rw [qHat,mul_div_cancel₀ _ (gamma_pos r.one).ne', qMean,← integral_const_mul,← sub_nonpos,
    ← integral_sub (share_integrable r.one hc i) ((qPart_integrable r.one hc i).const_mul _)]
  let f := fun x => share p c x i - 0.7*qPart p c x i
  have hi : IntegrableOn f (unit (d+1)) := (share_integrable r.one hc i).sub
    ((qPart_integrable r.one hc i).const_mul _)
  rw [unit_split_integrable hi i]
  apply integral_nonpos
  intro y
  by_cases hsli : IntegrableOn (fun x : ℝ => f (i.insertNth x y)) (Ioo 0 1)
  · let b := ∑ j, c (i.succAbove j) * |y j|^p
    have hb : 0 ≤ b := Finset.sum_nonneg fun j _ => mul_nonneg (hc _) (Real.rpow_nonneg (abs_nonneg _) _)
    obtain ⟨m,hm,hcmp⟩ := compare r hb
    have hcont := curve_cont r hh
    have ht : IntegrableOn (curve p h) (Ioo 0 1) :=
      (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hone : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo 0 1) := integrableOn_const (by simp)
    have hl : (∫ x in Ioo (0:ℝ) 1, f (i.insertNth x y)) ≤ ∫ x in Ioo (0:ℝ) 1, m*(1-curve p h x) := by
      refine integral_mono_ae hsli ((hone.sub ht).const_mul m) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxp : 0 < |x| := abs_pos.mpr hx.1.ne'
      have hz : c i * |x|^p = (|x|/h)^p := by
        rw [he,←Real.mul_rpow (by positivity) hxp.le,one_div,div_eq_inv_mul]
      dsimp [f,share,loss,qPart,curve]
      rw [powerSum_insert,Fin.insertNth_apply_same,hz]
      exact hcmp _ (by positivity)
    refine hl.trans ?_
    rw [integral_const_mul,integral_sub hone ht,setIntegral_const,Real.volume_real_Ioo,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le zero_le_one]
    apply mul_nonpos_of_nonneg_of_nonpos hm
    simpa using sub_nonpos.mpr (curve_area r hh hs)
  · exact le_of_eq (integral_undef hsli)
theorem small_angle (r : Range p) (hc : 0 ≤ c) (i : Fin (d+1))
    (hh : 0 < h) (hs : h ≤ 0.53) (he : c i = (1/h)^p)
    {u : ℝ} (hpos : 0 < qMean p c i) (hu : u * qMean p c i ≤ qHat p c i) : u < 0.79 := by
  have hr := small_ratio r hc i hh hs he
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right h hpos.le
  have hn := mul_le_mul_of_nonneg_left (hm.trans hu) (gamma_pos r.one).le
  linarith only [hpos,hn,hr,mul_le_mul_of_nonneg_right r.g.1 hpos.le]
end JointEntropy.PentCredit
