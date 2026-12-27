import JointEntropy.NineTariff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Nine-dimensional drop: the 0.16 budget

For z ≤ 0.8 an exponential tangent near log(4/3) and a rational
bound for the small positive exponential reduce the entire range to a
single cubic. For z ≥ 0.8 even the clipped positive term is unnecessary.
This proves the relaxed budget, not the sharper 0.146 in nine-marginal.
-/

open Real
namespace JointEntropy.Nine

/-- Tangent at log(4/3), rounded in the conservative direction. -/
private theorem retained_lower (z : ℝ) :
    0.75*(1.287-z) ≤ exp (-z) := by
  have hlog : log (3/4) ≤ -0.287 := by
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith only [log_three_lt_d9, log_two_gt_d9]
  have he := add_one_le_exp (-z - log (3/4))
  rw [exp_sub, exp_log (by norm_num), le_div_iff₀ (by norm_num)] at he
  linarith only [he,hlog]

/-- The reciprocal bound for exp(x) suffices up to T=1.7. -/
private theorem beta_lower {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1.7) :
    0.506-0.20*s ≤ (1-(1-0.25*0.506)*exp ((0.25/4.8)*s))/0.25 := by
  have heq : (0.25/4.8:ℝ) = 5/96 := by norm_num
  rw [heq, le_div_iff₀ (by norm_num)]
  have h : 5/96*s < 1 := by linarith only [hs.2]
  have he := exp_bound_div_one_sub_of_interval
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5/96) hs.1) h
  suffices (0.506-0.20*s)*0.25 ≤ 1-(1-0.25*0.506)*(1/(1-5/96*s)) by
    linarith only [this, he]
  rw [le_sub_comm, ← mul_div_assoc, div_le_iff₀ (sub_pos.mpr h)]
  linarith only [mul_nonneg hs.1 (sub_nonneg.mpr hs.2), hs.1]

/-- A nonnegative square and its product by 0.8-z certify the cubic.
No interpolation or sampled values of D are needed. -/
private theorem cubic_drop {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 0.8) :
    let r := 0.75*(1.287-z)
    let L := 1+0.6932+(1/6:ℝ)
    let J := (L-1)*(1-r)
    L*0.506-z-r*(L-J)*(0.506-0.20*(z+J)) ≤ 0.16 := by
  dsimp only
  have hs := sq_nonneg (z-0.355)
  linarith only [hs, mul_nonneg (sub_nonneg.mpr hz.2) hs, hz.1, hz.2]

/-- Uniform bound for the worst possible loss on an old label.
The physical constants are not rounded except for the prescribed log cap. -/
theorem drop_bound {z : ℝ} (hz : 0 ≤ z) :
    let r := Real.exp (-z)
    let L := 1+0.6932+(1/6:ℝ)
    let J := (L-1)*(1-r)
    let T := z+J
    let b := max 0 ((1-(1-0.25*0.506)*Real.exp ((0.25/4.8)*T))/0.25)
    L*0.506-z-r*(L-J)*b ≤ 0.16 := by
  intro r L J T b
  have hr : 0 ≤ r := (exp_pos _).le
  have hr1 : r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have hL : 0 ≤ L-1 := by unfold L; norm_num
  have hJ : 0 ≤ J := mul_nonneg hL (sub_nonneg.mpr hr1)
  have hJ' : J ≤ L-1 := mul_le_of_le_one_right hL (sub_le_self _ hr)
  have hl : 0 ≤ L-J := by linarith only [hJ']
  have hb : 0 ≤ b := le_max_left _ _
  rcases le_total 0.8 z with h | h
  · have h0 := mul_nonneg (mul_nonneg hr hl) hb
    have h1 : L*0.506-0.8 ≤ 0.16 := by unfold L; norm_num
    exact (sub_le_self _ h0).trans ((sub_le_sub_left h _).trans h1)
  let r₀ := 0.75*(1.287-z)
  let J₀ := (L-1)*(1-r₀)
  have hr₀ : 0 ≤ r₀ := by unfold r₀; linarith only [h]
  have hr' : r₀ ≤ r := retained_lower z
  have hJ₀ : J₀ ≤ L-1 := mul_le_of_le_one_right hL (sub_le_self _ hr₀)
  have hJle : J ≤ J₀ := mul_le_mul_of_nonneg_left (sub_le_sub_left hr' 1) hL
  have ht₀ : z+J₀ ≤ 1.7 := by
    have : L-1 ≤ 0.9 := by unfold L; norm_num
    exact (add_le_add h (hJ₀.trans this)).trans (by norm_num)
  have ht : T ∈ Set.Icc (0:ℝ) 1.7 :=
    ⟨add_nonneg hz hJ, (add_le_add_right hJle _).trans ht₀⟩
  have hb' : 0.506-0.20*(z+J₀) ≤ b :=
    (show 0.506-0.20*(z+J₀) ≤ 0.506-0.20*T by unfold T; linarith only [hJle]).trans
      ((beta_lower ht).trans (le_max_right _ _))
  have hl₀ : 0 ≤ L-J₀ := by linarith only [hJ₀]
  have hm := mul_le_mul (mul_le_mul hr' (sub_le_sub_left hJle L) hl₀ hr) hb'
    (by linarith only [ht₀]) (mul_nonneg hr hl)
  exact (sub_le_sub_left hm _).trans (cubic_drop ⟨hz,h⟩)

end JointEntropy.Nine
