import JointEntropy.PentCapacityMoment
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
variable {S : Set ℝ} {t z a : ℝ}
def rate (z : ℝ) := 1/2-z^2/6
theorem rate_bounds (hz : z ∈ Icc (0:ℝ) 1) : rate z ∈ Icc (0:ℝ) 1 := by
  unfold rate; constructor <;> nlinarith [hz.1,hz.2]
private theorem gap {u v : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hu' : u ≤ z*t) (hv : 0 ≤ v) (hv' : v ≤ t-z*t) :
    0 ≤ (1-z)*(3-z)/6*(z*t)*(u+v) - rate z*u*v + z^2/6*v^2 := by
  have hz0 := hz.1
  have hz1 := hz.2
  have h : 0 ≤ (1-z)*(3-z)/6*(z*t) := by
    have h1 : 0 ≤ 1-z := by linarith
    have h2 : 0 ≤ 3-z := by linarith
    positivity
  rcases le_total (rate z*v) ((1-z)*(3-z)/6*(z*t)) with hh|hh
  · linarith only [mul_le_mul_of_nonneg_right hh hu, mul_nonneg h hv,
      mul_nonneg (sq_nonneg z) (sq_nonneg v)]
  have h2 : 0 ≤ (3-z)*t-v := by linarith
  have h3 := mul_nonneg (sub_nonneg.mpr hv') (mul_nonneg (sq_nonneg z) h2)
  have h4 := mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hh)
  unfold rate at *
  linarith only [h3,h4]
theorem splitLine (hm : MeasurableSet S) (hs : S ⊆ Ioo (0:ℝ) 1) (t : ℝ)
    {f : ℝ → ℝ} (hi : IntegrableOn f S) :
    (∫ x in S, f x) = (∫ x in S ∩ Iic t, f x) + ∫ x in S ∩ Ioi t, f x ∧
    volume.real S = volume.real (S ∩ Iic t) + volume.real (S ∩ Ioi t) := by
  have he : S ∩ Iic t ∪ S ∩ Ioi t = S := by rw [← inter_union_distrib_left, Iic_union_Ioi,inter_univ]
  have hd : Disjoint (S ∩ Iic t) (S ∩ Ioi t) :=
    disjoint_left.mpr fun _ h k => (not_lt.mpr (mem_Iic.mp h.2)) (mem_Ioi.mp k.2)
  have hf : volume S ≠ ⊤ := measure_ne_top_of_subset hs measure_Ioo_lt_top.ne
  constructor
  · simpa only [he] using (setIntegral_union hd (hm.inter measurableSet_Ioi)
      (hi.mono_set inter_subset_left) (hi.mono_set inter_subset_left))
  · simpa only [he] using (measureReal_union (μ := volume) hd (hm.inter measurableSet_Ioi)
      (measure_ne_top_of_subset inter_subset_left hf) (measure_ne_top_of_subset inter_subset_left hf))
theorem short (hm : MeasurableSet S) (hs : S ⊆ Ioo (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (h : ∀ x ∈ S, x ≤ t) :
    rate z * lineB S ≤ ∫ x in S, max x (z*t) - 2*z/3*(z*t) := by
  let U := S ∩ Iic (z*t)
  let V := S ∩ Ioi (z*t)
  have hu : MeasurableSet U := hm.inter measurableSet_Iic
  have hv : MeasurableSet V := hm.inter measurableSet_Ioi
  have us : U ⊆ Ioo (0:ℝ) 1 := inter_subset_left.trans hs
  have vs : V ⊆ Ioo (0:ℝ) 1 := inter_subset_left.trans hs
  have hu1 : volume.real U ≤ z*t := by
    have he : U ⊆ Ioc (0:ℝ) (z*t) := fun _ hx => ⟨(hs hx.1).1,hx.2⟩
    simpa only [Real.volume_real_Ioc_of_le (mul_nonneg hz.1 ht),sub_zero] using
      measureReal_mono (μ := volume) he measure_Ioc_lt_top.ne
  have hv1 : volume.real V ≤ t-z*t := by
    have he : V ⊆ Ioc (z*t) t := fun _ hx => ⟨hx.2,h _ hx.1⟩
    simpa only [Real.volume_real_Ioc_of_le (mul_le_of_le_one_left ht hz.2)] using
      measureReal_mono (μ := volume) he measure_Ioc_lt_top.ne
  have he := gap hz ht measureReal_nonneg hu1 measureReal_nonneg hv1
  have ha := mul_le_mul_of_nonneg_left (ceilMoment hu us (t := z*t) (fun _ hx => hx.2)) (rate_bounds hz).1
  have hb := mul_le_mul_of_nonneg_left (floorMoment hv vs (t := z*t) (fun _ hx => le_of_lt hx.2))
    (sub_nonneg.mpr (rate_bounds hz).2)
  have hi : IntegrableOn (fun x => max x (z*t) - 2*z/3*(z*t)) S := ((lint hs).sup (cint hs (z*t))).sub (cint hs (2*z/3*(z*t)))
  have hx := splitLine hm hs (z*t) (lint hs)
  have he1 : EqOn (fun x => max x (z*t) - 2*z/3*(z*t)) (fun _ => z*t-2*z/3*(z*t)) U :=
    fun _ hx => congrArg (· - 2*z/3*(z*t)) (max_eq_right hx.2)
  have he2 : EqOn (fun x => max x (z*t) - 2*z/3*(z*t)) (fun x => x-2*z/3*(z*t)) V :=
    fun _ hx => congrArg (· - 2*z/3*(z*t)) (max_eq_left (le_of_lt hx.2))
  rw [lineB,hx.1,hx.2,(splitLine hm hs (z*t) hi).1, setIntegral_congr_fun hu he1,
    setIntegral_congr_fun hv he2, integral_sub (lint vs) (cint vs _), setIntegral_const,setIntegral_const]
  simp only [smul_eq_mul]
  unfold lineB at ha
  unfold rate at he ha hb ⊢
  simp only [U,V] at he ha hb
  linarith only [he,ha,hb]
theorem extend (hm : MeasurableSet S) (hs : S ⊆ Ioo (0:ℝ) 1) (ht : 0 ≤ t) (ha : 0 ≤ a)
    {f : ℝ → ℝ} (hi : IntegrableOn f S)
    (h : ∀ U : Set ℝ, MeasurableSet U → U ⊆ Ioo (0:ℝ) 1 → (∀ x ∈ U, x ≤ t) →
      a * lineB U ≤ ∫ x in U, f x) (hg : ∀ x > t, f x = 2*a*x) :
    a * lineB S ≤ ∫ x in S, f x := by
  have hx := splitLine hm hs t (lint hs)
  have hv : MeasurableSet (S ∩ Ioi t) := hm.inter measurableSet_Ioi
  have vs : S ∩ Ioi t ⊆ Ioo (0:ℝ) 1 := inter_subset_left.trans hs
  have hu := h _ (hm.inter measurableSet_Iic) (inter_subset_left.trans hs) (fun _ hx => hx.2)
  have he : S ∩ Iic t ⊆ Ioc 0 t := fun _ hx => ⟨(hs hx.1).1,hx.2⟩
  have hh : volume.real (S ∩ Iic t) ≤ t := by
    simpa only [Real.volume_real_Ioc_of_le ht,sub_zero] using measureReal_mono (μ := volume) he measure_Ioc_lt_top.ne
  have h1 := mul_le_mul_of_nonneg_left (floorMoment hv vs (t := t) (fun _ hx => le_of_lt hx.2)) ha
  have h2 := mul_le_mul_of_nonneg_right hh (mul_nonneg ha (measureReal_nonneg (μ := volume) (s := S ∩ Ioi t)))
  have h3 : EqOn f (fun x => 2*a*x) (S ∩ Ioi t) := fun x hx => hg x hx.2
  rw [lineB,hx.1,hx.2,(splitLine hm hs t hi).1,setIntegral_congr_fun hv h3,integral_const_mul]
  unfold lineB at hu
  linarith only [h1,h2,hu]
end JointEntropy.Grid.PentCapacity
