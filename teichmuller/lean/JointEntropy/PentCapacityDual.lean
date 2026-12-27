import JointEntropy.PentCapacityMax
import Mathlib.Analysis.MeanInequalities
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
variable {p x y a b : ℝ}
theorem dual (hp : 1 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ (Real.conjExponent p) + b ^ (Real.conjExponent p) ≤ 1) :
    a*x+b*y ≤ (x^p+y^p)^(1/p) := by
  have hc := Real.HolderConjugate.conjExponent hp
  have hf : ∀ i ∈ Finset.univ, ![x,y] i ≥ 0 := by intro i _; fin_cases i <;> assumption
  have hg : ∀ i ∈ Finset.univ, ![a,b] i ≥ 0 := by intro i _; fin_cases i <;> assumption
  have he := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := ![x,y]) (g := ![a,b]) hc hf hg
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at he
  rw [mul_comm a,mul_comm b]
  exact he.trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (by positivity) h (one_div_nonneg.mpr hc.symm.pos.le)))
theorem cert {c : ℝ} (hp : 1 < p) (hp' : p ≤ 9.411) (ha : a ∈ Icc (0:ℝ) 1)
    (hc : 0 ≤ c) (h : a^19 ≤ c^17) : a ^ (Real.conjExponent p) ≤ c := by
  have hq : (19:ℝ)/17 ≤ Real.conjExponent p := by
    rw [Real.conjExponent,le_div_iff₀ (by linarith : 0 < p-1)]; linarith
  rcases ha.1.eq_or_lt with h0|h0
  · rw [← h0,Real.zero_rpow (by linarith : Real.conjExponent p ≠ 0)];exact hc
  refine (Real.rpow_le_rpow_of_exponent_ge h0 ha.2 hq).trans ?_
  apply le_of_pow_le_pow_left₀ (n := 17) (by norm_num) hc
  rw [← Real.rpow_natCast,← Real.rpow_mul ha.1,show (19:ℝ)/17*(17:ℕ) = ((19:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact h
def mix (x y : ℝ) :=
  36/175 * (max x (0.75*y) + max (0.75*x) y) +
  64/193 * (max x (0.93*y) + max (0.93*x) y)
theorem mix_comm (x y : ℝ) : mix x y = mix y x := by
  unfold mix
  rw [max_comm y (0.75*x),max_comm (0.75*y) x,max_comm y (0.93*x),max_comm (0.93*y) x];ring
theorem mix_order (hp : 1 < p) (hp' : p ≤ 9.411) (hy : 0 ≤ y) (hxy : y ≤ x) :
    mix x y ≤ (x^p+y^p)^(1/p) := by
  have hx := hy.trans hxy
  unfold mix
  rw [max_eq_left (show 0.75*y ≤ x by linarith),max_eq_left (show 0.93*y ≤ x by linarith)]
  rcases le_total y (0.75*x) with h|h
  · rw [max_eq_left h,max_eq_left (show y ≤ 0.93*x by linarith)]
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx p)
      (le_add_of_nonneg_right (Real.rpow_nonneg hy p) : x^p ≤ x^p+y^p)
      (one_div_nonneg.mpr (by linarith : 0 ≤ p))
    rw [← Real.rpow_mul hx,mul_one_div_cancel (by linarith : p ≠ 0),Real.rpow_one] at hh
    linarith only [hh]
  rw [max_eq_right h]
  rcases le_total y (0.93*x) with k|k
  · rw [max_eq_left k]
    have h1 := cert (a := 148/175) (c := 0.829205) hp hp' (by norm_num) (by norm_num) (by norm_num)
    have h2 := cert (a := 36/175) (c := 0.170795) hp hp' (by norm_num) (by norm_num) (by norm_num)
    linarith only [dual (a := 148/175) (b := 36/175) hp hx hy (by norm_num) (by norm_num) (by linarith only [h1,h2])]
  rw [max_eq_right k]
  have h1 := cert (a := 36/175+64/193) (c := 1/2) hp hp' (by norm_num) (by norm_num) (by norm_num)
  linarith only [dual (a := 36/175+64/193) (b := 36/175+64/193) hp hx hy
    (by norm_num) (by norm_num) (by linarith only [h1])]
theorem mix_le (hp : 1 < p) (hp' : p ≤ 9.411) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    mix x y ≤ (x^p+y^p)^(1/p) := by
  rcases le_total y x with h|h
  · exact mix_order hp hp' hy h
  rw [mix_comm,add_comm]; exact mix_order hp hp' hx h
end JointEntropy.Grid.PentCapacity
