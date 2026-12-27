import JointEntropy.PentCapacityPair
import JointEntropy.MergeMeanBase
/-! Two simultaneous position charges, by four deterministic maxima. -/
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
open Site
variable {d m : ℕ} [NeZero m] {i j : Fin d} {T U p f g : ℝ}
def M (f g : ℝ) := max f g + Real.sqrt ((max f g)^2 + 2.92*(min f g)^2)
theorem M_nonneg (hf : 0 ≤ f) (g : ℝ) : 0 ≤ M f g :=
  add_nonneg (le_max_of_le_left hf) (Real.sqrt_nonneg _)
theorem M_comm (f g : ℝ) : M f g = M g f := by unfold M; rw [max_comm,min_comm]
private theorem finish {A B C : ℝ} (hf : 0 ≤ f) (_hg : 0 ≤ g) (hB : 0 ≤ B) (h : B ≤ A)
    (hC : 0 ≤ C) (hl : 0 < A → 2.92*A^2 + B^2 ≤ 5.84*A*C) :
    f*A + g*B ≤ M f g * C := by
  rcases (hB.trans h).eq_or_lt with hz|ha
  · rw [le_antisymm h (hz ▸ hB),← hz,mul_zero,mul_zero,add_zero]; exact mul_nonneg (M_nonneg hf _) hC
  have hre : f*A+g*B ≤ max f g*A+min f g*B := by
    rcases le_total f g with h1|h1
    · rw [max_eq_right h1,min_eq_left h1]; nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
    rw [max_eq_left h1,min_eq_right h1]
  have hm := M_nonneg hf g
  rcases hm.eq_or_lt with h0|h0
  · have hx : max f g ≤ M f g := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    nlinarith only [hf,_hg,le_max_left f g,le_max_right f g,h0,hx,
      mul_le_mul_of_nonneg_right ((le_max_left f g).trans hx) ha.le,
      mul_le_mul_of_nonneg_right ((le_max_right f g).trans hx) hB,congrArg (· * A) h0,congrArg (· * B) h0,congrArg (· * C) h0]
  have he : (M f g)^2 = 2*max f g*M f g+2.92*(min f g)^2 := by
    unfold M
    linarith only [Real.sq_sqrt (by positivity : 0 ≤ (max f g)^2 + 2.92*(min f g)^2)]
  refine hre.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 5.84*A*M f g by positivity)
  linarith only [mul_le_mul_of_nonneg_left (hl ha) (sq_nonneg (M f g)),
    congrArg (· * A^2) he,sq_nonneg (M f g*B-2.92*A*min f g)]
theorem ordered (E : Set (Cell d m)) (hij : i ≠ j) (hT : 0 < T) (hU : 0 < U)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (h : U*position E j ≤ T*position E i)
    {w : Pt d → ℝ} (hw : Continuous w)
    (hw' : ∀ u ∈ unit d, mix (T*u i) (U*u j) ≤ w u) :
    f*T*position E i+g*U*position E j ≤ M f g * weightSum (fun x => avg x w) E := by
  rw [mul_assoc,mul_assoc g,region_avg E hw]
  have h1 : blend E i j T U ≤ income E w := by
    rw [blend_eq,income,income]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_mono_on ((unit_integrable (by unfold mix; fun_prop)).mono_set (region_sub E))
      ((unit_integrable hw).mono_set (region_sub E)) (region_measurable E)
      fun u hu => hw' u (region_sub E hu)
  have h2 : 0 ≤ income E w := by
    unfold income
    refine mul_nonneg (by positivity) (setIntegral_nonneg (region_measurable E) fun u hu => ?_)
    have hu' := region_sub E hu
    have hx := (hu' i (mem_univ _)).1
    have hy := (hu' j (mem_univ _)).1
    refine le_trans ?_ (hw' u hu')
    unfold mix; positivity
  refine finish hf hg (mul_nonneg hU.le (pos_nn E j)) h h2 (fun ha => ?_)
  exact (blend_lower E hij hT hU ha h).trans (mul_le_mul_of_nonneg_left h1 (by positivity))
theorem capacity (E : Set (Cell d m)) (hij : i ≠ j) (hT : 0 < T) (hU : 0 < U)
    (hp : 1 < p) (hp' : p ≤ 9.411) (hf : 0 ≤ f) (hg : 0 ≤ g)
    {w : Pt d → ℝ} (hw : Continuous w)
    (hw' : ∀ u ∈ unit d, ((T*u i)^p + (U*u j)^p)^(1/p) ≤ w u) :
    f*T*position E i+g*U*position E j ≤ M f g * weightSum (fun x => avg x w) E := by
  have he (u) (hu : u ∈ unit d) := (mix_le hp hp' (mul_nonneg hT.le (hu i (mem_univ _)).1.le)
    (mul_nonneg hU.le (hu j (mem_univ _)).1.le)).trans (hw' u hu)
  rcases le_total (U*position E j) (T*position E i) with h|h
  · exact ordered E hij hT hU hf hg h hw he
  rw [add_comm,M_comm]
  exact ordered E hij.symm hU hT hg hf h hw (by intro u hu; rw [mix_comm]; exact he u hu)
theorem pair_root {c : Pt d} (hc : 0 ≤ c) (hij : i ≠ j) (hp : 1 < p)
    (t : ℝ) (ht : 0 ≤ t) (u : Pt d) (hi : 0 ≤ u i) (hj : 0 ≤ u j) :
    (((c i)^(1/p)*u i)^p + ((c j)^(1/p)*u j)^p)^(1/p) ≤ rootCost p c t u := by
  have hp0 := zero_lt_one.trans hp
  have h := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := Finset.univ)
    (f := fun k => c k*|u k|^p) (Finset.subset_univ _) (fun k _ _ => mul_nonneg (hc k) (by positivity))
  rw [Finset.sum_pair hij,abs_of_nonneg hi,abs_of_nonneg hj] at h
  rw [Real.mul_rpow (Real.rpow_nonneg (hc i) _) hi,Real.mul_rpow (Real.rpow_nonneg (hc j) _) hj,
    one_div,Real.rpow_inv_rpow (hc i) hp0.ne',Real.rpow_inv_rpow (hc j) hp0.ne',rootCost,one_div]
  exact Real.rpow_le_rpow (add_nonneg (mul_nonneg (hc i) (by positivity)) (mul_nonneg (hc j) (by positivity)))
    (h.trans (le_add_of_nonneg_left (Real.rpow_nonneg ht p))) (by positivity)
theorem graph {c : Pt d} (hc : 0 ≤ c) (E : Set (Cell d m)) (hij : i ≠ j)
    (hi : 0 < c i) (hj : 0 < c j) (hp : 1 < p) (hp' : p ≤ 9.411) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (t : ℝ) (ht : 0 ≤ t) :
    f*(c i)^(1/p)*position E i + g*(c j)^(1/p)*position E j ≤ M f g * graphPay p c E (fun _ => t) :=
  capacity E hij (by positivity) (by positivity) hp hp' hf hg (rootCost_continuous hp c t)
    (fun u hu => pair_root hc hij hp t ht u (hu i (mem_univ _)).1.le (hu j (mem_univ _)).1.le)
end JointEntropy.Grid.PentCapacity
