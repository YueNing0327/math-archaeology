import JointEntropy.CrossDefs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! min-coordinate.md §§2.1 and 4. The remaining cost is an increasing
positive part. Its mass is the area of a triangle, and moving any
measurable set to the right endpoint can only increase the charge. -/
open MeasureTheory Set
namespace JointEntropy.Cross

theorem gap_continuous (b : ℝ) : Continuous (gap b) :=
  continuous_const.max (continuous_const.sub
    ((continuous_const.sub (continuous_const.mul continuous_id')).div_const b))

theorem gap_mono {b : ℝ} (hb : 0 < b) : Monotone (gap b) := by
  intro x y hxy
  exact max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy (by norm_num : (0:ℝ) ≤ 0.71)) 1) hb.le) γ)

/-- Exact positive-part form of the triangle in (6). -/
theorem gap_mass {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 0.71) :
    (∫ y in Ioo (0:ℝ) 1, gap b y) = (max 0 (γ*b-0.29))^2/(1.42*b) := by
  have hb0 := hb.1
  let t := (1-γ*b)/0.71
  have ht : 0 ≤ t := by
    unfold t γ
    exact div_nonneg (by linarith only [hb.2]) (by norm_num)
  have hzero {y : ℝ} (hy : y ≤ t) : gap b y = 0 := by
    rw [gap, max_eq_left]
    rw [sub_nonpos, le_div_iff₀ hb0]
    have hy' := (le_div_iff₀ (by norm_num : (0:ℝ) < 0.71)).mp hy
    linarith only [hy']
  have hleft {x : ℝ} (hx : x ≤ t) : (∫ y in Ioo (0:ℝ) x, gap b y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hy => hzero (hy.2.le.trans hx)
  rcases le_or_gt 1 t with hu|hu
  · have h : γ*b-0.29 ≤ 0 := by
      have h' := (le_div_iff₀ (by norm_num : (0:ℝ) < 0.71)).mp hu
      linarith only [h']
    rw [hleft hu, max_eq_left h]
    simp
  have h : 0 ≤ γ*b-0.29 := by
    have h' := (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.71)).mp hu
    linarith only [h']
  have hright : (∫ y in t..(1:ℝ), gap b y) = 0.71/(2*b)*(1-t)^2 := by
    have he (y : ℝ) (hy : y ∈ uIcc t 1) :
        HasDerivAt (fun x => 0.71/(2*b)*(x-t)^2) (gap b y) y := by
      have hy' := (uIcc_of_le hu.le ▸ hy : y ∈ Icc t 1).1
      have hpos : 0 ≤ γ-(1-0.71*y)/b := by
        rw [sub_nonneg, div_le_iff₀ hb0]
        have h' := (div_le_iff₀ (by norm_num : (0:ℝ) < 0.71)).mp hy'
        linarith only [h']
      rw [gap, max_eq_right hpos]
      convert (((hasDerivAt_id' y).sub_const t).pow 2).const_mul (0.71/(2*b)) using 1
      unfold t
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt he ((gap_continuous b).intervalIntegrable _ _)]
    simp
  have h0 : (∫ y in (0:ℝ)..t, gap b y) = 0 := by
    rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, hleft le_rfl]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals ((gap_continuous b).intervalIntegrable 0 t)
      ((gap_continuous b).intervalIntegrable t 1), h0, zero_add, hright, max_eq_right h]
  unfold t
  field_simp
  ring

theorem gap_bound {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 0.71) :
    (∫ y in Ioo (0:ℝ) 1, gap b y) ≤ 0.19*b := by
  have hb0 := hb.1
  have h : max 0 (γ*b-0.29) ≤ 0.518*b := by
    refine max_le (by positivity) ?_
    unfold γ
    linarith only [hb.2]
  rw [gap_mass hb, div_le_iff₀ (by positivity : 0 < 1.42*b)]
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans (by nlinarith only [sq_nonneg b])

/-- The lower endpoint is fixed and the primitive is convex even
to the left of it, using the oriented interval integral. -/
theorem gap_convex {b : ℝ} (hb : 0 < b) (l : ℝ) :
    ConvexOn ℝ univ (fun c => ∫ y in l..c, gap b y) := by
  have hc := gap_continuous b
  have hd (c : ℝ) : HasDerivAt (fun x => ∫ y in l..x, gap b y) (gap b c) c :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable l c)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt) ?_
  simp_rw [show deriv (fun c => ∫ y in l..c, gap b y) = gap b from funext fun x => (hd x).deriv]
  exact gap_mono hb

/-- Center at gap b l. All values discarded from the left are now
nonpositive, and all values filled on the right are nonnegative. -/
theorem gap_right {b l c : ℝ} {E : Set ℝ} (hb : 0 < b)
    (hE : MeasurableSet E) (hs : E ⊆ Ioo 0 c) (he : volume.real E = c-l) :
    (∫ y in E, gap b y) ≤ ∫ y in l..c, gap b y := by
  classical
  have hl : l ≤ c := sub_nonneg.mp (he ▸ measureReal_nonneg)
  have hEfin : volume E ≠ ⊤ := measure_ne_top_of_subset hs measure_Ioo_lt_top.ne
  have hgi : IntegrableOn (gap b) E :=
    ((gap_continuous b).integrableOn_Icc (a := 0) (b := c)).mono_set
      (hs.trans Ioo_subset_Icc_self)
  have hgj : IntegrableOn (gap b) (Ioc l c) :=
    (gap_continuous b).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  let f := fun y => gap b y-gap b l
  have hi : IntegrableOn f E := hgi.sub (integrableOn_const hEfin)
  have hj : IntegrableOn f (Ioc l c) := hgj.sub (integrableOn_const measure_Ioc_lt_top.ne)
  have hm (y : ℝ) : E.indicator f y ≤ (Ioc l c).indicator f y := by
    by_cases hy : y ∈ Ioc l c
    · rw [indicator_of_mem hy]
      by_cases he' : y ∈ E
      · rw [indicator_of_mem he']
      rw [indicator_of_notMem he']
      exact sub_nonneg.mpr (gap_mono hb hy.1.le)
    rw [indicator_of_notMem hy]
    by_cases he' : y ∈ E
    · rw [indicator_of_mem he']
      have hyl : y ≤ l := le_of_not_gt fun h => hy ⟨h,(hs he').2.le⟩
      exact sub_nonpos.mpr (gap_mono hb hyl)
    rw [indicator_of_notMem he']
  have h := integral_mono (hi.integrable_indicator hE)
    (hj.integrable_indicator measurableSet_Ioc) hm
  rw [integral_indicator hE, integral_indicator measurableSet_Ioc] at h
  unfold f at h
  rw [integral_sub hgi.integrable (integrableOn_const hEfin).integrable,
    integral_sub hgj.integrable (integrableOn_const measure_Ioc_lt_top.ne).integrable,
    setIntegral_const, setIntegral_const, he, Real.volume_real_Ioc_of_le hl] at h
  rw [intervalIntegral.integral_of_le hl]
  linarith only [h]

end JointEntropy.Cross
