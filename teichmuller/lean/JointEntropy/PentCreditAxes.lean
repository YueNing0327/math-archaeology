import JointEntropy.PentCreditPBound
import JointEntropy.PentCreditRealRows

noncomputable section
namespace JointEntropy.PentCredit
open Set JointEntropy.Grid MeasureTheory
set_option maxHeartbeats 800000
variable {p h w x z m l a : ℝ}

variable {c : Pt 4} {i k : Fin 4} {y : Pt 4}

theorem project_axes (hne : i ≠ k) {f : Pt 4 → ℝ} (hf : IntegrableOn f (unit 4))
    {g : ℝ → ℝ → ℝ} (hg : Nice 1 1 g)
    (hl : ∀ y ∈ unit 4, f y ≤ g (y i) (y k)) : (∫ y in unit 4, f y) ≤ plane 1 1 g := by
  let F := fun y : Pt 4 => g (y i) (y k)
  have hi : IntegrableOn F (unit 4) := by
    have hm : Measurable F := hg.meas.comp (show Measurable (fun y : Pt 4 => (y i,y k)) by fun_prop)
    refine IntegrableOn.of_bound (by rw [unit_volume];simp) hm.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (unit 4) by exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioo)] with y hy
    have h := hg.bd (y i) (hy i (mem_univ _)) (y k) (hy k (mem_univ _))
    exact (Real.norm_of_nonneg h.1).le.trans h.2
  refine (setIntegral_mono_on hf hi (by exact MeasurableSet.pi (Set.to_countable _) fun _ _ => measurableSet_Ioo) hl).trans_eq ?_
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hne
  have hi₁ := ((unit_integrable_iff k F).mp hi).integral_prod_right
  rw [unit_split_integrable hi k,unit_split_integrable hi₁ j]
  simp only [F,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same,setIntegral_const,
    Measure.real,unit_volume,ENNReal.toReal_one,one_smul]
  rfl

theorem two_terms (_r : Range p) (hc : 0 ≤ c) (hne : i ≠ k) (hy : y ∈ unit 4)
    (hh : 0 < h) (hw : 0 < w) (hi : c i = (1/h)^p) (hk : c k = (w/h)^p) :
    c i * |y i|^p = (y i)^p / h^p ∧
    ((y i)^p + (w*y k)^p) / h^p ≤ powerSum p c y := by
  have h₁ : 0 < y i := (hy i (mem_univ _)).1
  have h₂ : 0 < y k := (hy k (mem_univ _)).1
  have he : c i * |y i|^p = (y i)^p / h^p := by
    rw [hi,abs_of_pos h₁,Real.div_rpow zero_le_one hh.le,Real.one_rpow,div_mul_eq_mul_div,one_mul]
  refine ⟨he,?_⟩
  have he₂ : c k * |y k|^p = (w*y k)^p / h^p := by
    rw [hk,abs_of_pos h₂,Real.div_rpow hw.le hh.le,Real.mul_rpow hw.le h₂.le,div_mul_eq_mul_div]
  rw [add_div,← he,← he₂,powerSum]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => c j * |y j|^p)
    (Finset.subset_univ ({i,k} : Finset (Fin 4))) (fun j _ _ => mul_nonneg (hc _) (Real.rpow_nonneg (abs_nonneg _) _))
  simpa only [Finset.sum_pair hne] using hsum

theorem scale_q (r : Range p) (hh : 0 < h) (hx : 0 < x) (hz : 0 ≤ z) :
    h * (x^p / h^p * disc p ((x^p + z^p) / h^p)) = qm p h x z := by
  have hp := Real.rpow_pos_of_pos hh p
  rw [disc,show 1+(x^p+z^p)/h^p = (h^p+z^p+x^p)/h^p by field_simp;ring,
    Real.div_rpow (by positivity) hp.le,← Real.rpow_mul hh.le,mul_neg p,r.pg,
    show p-3+2 = p-1 by ring,Real.rpow_neg hh.le,Real.rpow_sub_one hh.ne',qm,marg]
  field_simp

theorem real_q (r : Range p) (hc : 0 ≤ c) (hne : i ≠ k)
    (hh : 0 < h) (hw : 0 < w) (hi : c i = (1/h)^p) (hk : c k = (w/h)^p)
    (hl : 0 ≤ l) (hlh : l ≤ h) (ha : 0 ≤ a) (haw : a ≤ w) :
    h*qMean p c i ≤ Q l a := by
  rw [qMean,← integral_const_mul]
  refine (project_axes hne ((qPart_integrable r.one hc i).const_mul h) (qm_scaled r hl ha) ?_).trans
    (Q_bound r hl ha)
  intro y hy
  have hx : 0 < y i := (hy i (mem_univ _)).1
  have hz : 0 < y k := (hy k (mem_univ _)).1
  obtain ⟨he,hb⟩ := two_terms r hc hne hy hh hw hi hk
  rw [qPart,he]
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (disc_dec r (by positivity) hb) (by positivity : 0 ≤ (y i)^p/h^p)) hh.le
  rw [scale_q r hh hx (by positivity)] at ht
  exact ht.trans (marg_dec r hx (by positivity) (add_le_add
    (Real.rpow_le_rpow hl hlh (zero_lt_one.trans r.one).le)
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_right haw hz.le) (zero_lt_one.trans r.one).le)))

end JointEntropy.PentCredit
