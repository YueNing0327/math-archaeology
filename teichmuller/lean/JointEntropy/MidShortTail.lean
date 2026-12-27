import JointEntropy.BudgetDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-!
The low z tail of unified_mid.md §2. We use the exact physical coefficients
of ten-small.md §1, rather than their interval bounds on the compact strip.
-/

noncomputable section
open Set
namespace JointEntropy

/-- A strict quadratic refinement of Bernoulli for the short-height window.
Bound the derivative by applying the usual Bernoulli inequality to the
numerator of (1+t)^(γ-1) = (1+t)^γ / (1+t). -/
private theorem short_rpow_gap {γ Z : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) 0.84) (hZ : Z ∈ Ioc (0:ℝ) (1/32)) :
    (1+Z)^γ < 1 + γ*(Z-Z^2/13) := by
  let f : ℝ → ℝ := fun t ↦ 1 + γ*(t-t^2/13) - (1+t)^γ
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt f (γ*(1-2*t/13) - γ*(1+t)^(γ-1)) t := by
    have hi := hasDerivAt_id' t
    have hr := ((hi.const_add (1:ℝ)).rpow_const (p := γ) (.inl (by dsimp; positivity)))
    have hp := ((hi.sub ((hi.pow 2).div_const 13)).const_mul γ).const_add (1:ℝ)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul] using! hp.sub hr
  have hinc : StrictMonoOn f (Icc 0 Z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Z)
    · exact fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Icc] at ht
    have ht0 := ht.1
    have ht1 := ht.2.trans_le hZ.2
    rw [(hd t ht0.le).deriv, ← mul_sub]
    refine mul_pos hγ.1 (sub_pos.mpr ?_)
    rw [Real.rpow_sub_one (by positivity), div_lt_iff₀ (by positivity)]
    have hpow := rpow_one_add_le_one_add_mul_self (s := t) (by linarith)
      hγ.1.le (by linarith only [hγ.2])
    linarith only [hpow, mul_le_mul_of_nonneg_right hγ.2 ht0.le,
      mul_lt_mul_of_pos_right ht1 ht0, ht0]
  have h := hinc (left_mem_Icc.mpr hZ.1.le) (right_mem_Icc.mpr hZ.1.le) hZ.1
  simpa [f, sub_pos] using h

private theorem short_discount {γ x : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) :
    1 - γ*x ≤ (1+x)^(-γ) ∧ (1+x)^(-γ) ≤ 1 := by
  refine ⟨?_, Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hx)
    (neg_nonpos.mpr hγ)⟩
  rw [Real.rpow_def_of_pos (by positivity)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+x)) hγ]


/-- Coefficient estimates in terms of Z and the auxiliary power B = Λ^p. -/
private theorem short_coefficients {γ Z B : ℝ}
    (hγ : γ ∈ Ioc (0:ℝ) 0.84) (hZ : Z ∈ Ioc (0:ℝ) (1/32)) (hB : 59049 ≤ B) :
    let r := (1+Z)^(-γ)
    let R := (1+Z/B)^(-γ)
    let q := Z*r
    let h := (1-r)/(γ*q)
    let h₂ := 0.52*11.48*(1-R)/(γ*q)
    let s := (0.52*11.48*R-r)/q
    0 ≤ h ∧ Z/13 < 1-h ∧ 4.96 < s*Z ∧ h₂ < 0.001 := by
  intro r R q h h₂ s
  have hg := hγ.1
  have hz := hZ.1
  have hb : 0 < B := by linarith only [hB]
  have hr : 1-γ*Z ≤ r ∧ r ≤ 1 := short_discount hg.le hz.le
  have hR : 1-γ*(Z/B) ≤ R ∧ R ≤ 1 := short_discount hg.le (by positivity)
  have hr' : 31/32 ≤ r := by
    linarith only [hr.1, mul_le_mul_of_nonneg_right hγ.2 hz.le, hZ.2]
  have hr0 : 0 < r := by linarith only [hr']
  have hq : 0 < q := mul_pos hz hr0
  have hB' : Z/B ≤ Z/59049 :=
    div_le_div_of_nonneg_left hz.le (by norm_num) hB
  have hR' : 0.999 < R := by
    linarith only [hR.1, mul_le_mul_of_nonneg_right hγ.2 (by positivity : 0 ≤ Z/B),
      hB', hZ.2]
  refine ⟨div_nonneg (sub_nonneg.mpr hr.2) (mul_pos hg hq).le, ?_, ?_, ?_⟩
  · have hrpow : r * (1+Z)^γ = 1 := by
      unfold r
      rw [Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]
    unfold h q
    rw [lt_sub_comm, div_lt_iff₀ (mul_pos hg hq)]
    linarith only [hrpow, mul_lt_mul_of_pos_left (short_rpow_gap hγ hZ) hr0]
  · unfold s q
    rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hz hr0)]
    linarith only [mul_le_mul_of_nonneg_left hr.2 hz.le,
      mul_lt_mul_of_pos_left hR' hz, hz]
  · unfold h₂ q
    rw [div_lt_iff₀ (mul_pos hg hq)]
    linarith only [hR.1, mul_le_mul_of_nonneg_left hB' hg.le,
      mul_le_mul_of_nonneg_left hr' (mul_pos hg hz).le, mul_pos hg hz]


/-- A tangent at 64 bounds Z log(26/Z) without a derivative test or a
numerical logarithm certificate. -/
private theorem short_log {Z : ℝ} (hZ : Z ∈ Ioc (0:ℝ) (1/32)) :
    Real.log (26/Z)*Z ≤ 1 := by
  have hz := hZ.1
  have h64 : Real.log 64 ≤ 14 := by
    rw [show (64:ℝ) = 8^2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 26/Z/64)
  rw [Real.log_div (by positivity) (by norm_num : (64:ℝ) ≠ 0)] at h
  linarith only [mul_le_mul_of_nonneg_right h hz.le, mul_le_mul_of_nonneg_right h64 hz.le,
    div_mul_cancel₀ (26:ℝ) hz.ne', hZ.2]

private theorem short_demand {Z a F q : ℝ} (hZ : Z ∈ Ioc (0:ℝ) (1/32))
    (ha : Z/13 < a) (ha' : a ≤ 1) (hF : F ∈ Icc (1:ℝ) 1.431) (hq : 0 ≤ q) :
    demand F a q * Z ≤ 2.862 := by
  have hz := hZ.1
  have ha0 : 0 < a := by linarith only [hz, ha]
  have hF0 : 0 ≤ F := zero_le_one.trans hF.1
  have hw : F*(1+a) ≤ 2.862 := by
    calc
      _ ≤ 1.431 * 2 := mul_le_mul hF.2 (by linarith only [ha']) (by positivity) (by norm_num)
      _ = 2.862 := by norm_num
  have hfrac : (1+a)/(a+q) ≤ 26/Z := by
    rw [div_le_div_iff₀ (by positivity) hz]
    linarith only [ha, hq, mul_le_mul_of_nonneg_right ha' hz.le]
  have hlog := Real.log_le_log (by positivity) hfrac
  unfold demand
  rw [mul_assoc]
  exact (mul_le_of_le_one_right (by positivity)
    ((mul_le_mul_of_nonneg_right hlog hz.le).trans (short_log hZ))).trans hw

private theorem short_budget {Z a F D s J b : ℝ}
    (hZ : Z ∈ Ioc (0:ℝ) (1/32)) (ha : Z/13 < a) (ha' : a ≤ 1)
    (hF : F ∈ Icc (1:ℝ) 1.431) (hD : 0 ≤ D)
    (hs : 4.96 < s*Z) (hJ : J < 3.37) (hb : b ∈ Ioc (0:ℝ) 1) :
    let C := min (2*Real.log 2/0.173*(1-b)) (-2*Real.log b)
    max 0 (demand F a (D*b) - a*C) ≤ s-J := by
  intro C
  have hz := hZ.1
  have ha0 : 0 ≤ a := by linarith only [hz, ha]
  have hc : 0 ≤ C := le_min
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (Real.log_nonneg (by norm_num))) (by norm_num)) (sub_nonneg.mpr hb.2))
    (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hb.1.le hb.2))
  have hs' : 2.862 < (s-J)*Z := by
    linarith only [hs, mul_lt_mul_of_pos_right hJ hz, hZ.2]
  apply max_le
  · exact le_of_mul_le_mul_right (by rw [zero_mul]; linarith only [hs']) hz
  · refine (sub_le_self _ (mul_nonneg ha0 hc)).trans ?_
    exact le_of_mul_le_mul_right
      ((short_demand hZ ha ha' hF (mul_nonneg hD hb.1.le)).trans hs'.le) hz


/- Here Λ occurs only in the auxiliary discount and in the base projection.
The unscaled payment multiplier A is retained in h₂ and s. -/
def midShortGamma (p : ℝ) := 1-1/p
def midShortR (p z : ℝ) := (1+z^p)^(-midShortGamma p)
def midShortRΛ (p z : ℝ) :=
  (1+z^p/(0.818*11.48:ℝ)^p)^(-midShortGamma p)
def midShortQ (p z : ℝ) := z^p*midShortR p z
def midShortH (p z : ℝ) := (1-midShortR p z)/(midShortGamma p*midShortQ p z)
def midShortH₂ (p z : ℝ) :=
  0.52*11.48*(1-midShortRΛ p z)/(midShortGamma p*midShortQ p z)
def midShortS (p z : ℝ) := (0.52*11.48*midShortRΛ p z-midShortR p z)/midShortQ p z
def midShortD (p z : ℝ) :=
  (1-0.52)*(1+1/z^p)^midShortGamma p +
    0.52*((1+1/z^p)/(1+(0.818*11.48/z)^p))^midShortGamma p
def midShortJ (p z M loss : ℝ) :=
  midShortH p z*(1+0.173+1.867*M+loss) + 5.21*midShortH₂ p z

variable {p z M loss b : ℝ}

/-- This also gives the sharper power cutoff used in dimension ten. -/
theorem mid_short_Z_ten (hp : 6 ≤ p) (hz : z ∈ Ioc (0:ℝ) (1/2)) :
    z^p ≤ 1/64 := by
  calc
    _ ≤ z^(6:ℝ) := Real.rpow_le_rpow_of_exponent_ge hz.1 (hz.2.trans (by norm_num)) hp
    _ ≤ (1/2:ℝ)^(6:ℝ) := Real.rpow_le_rpow hz.1.le hz.2 (by norm_num)
    _ = _ := by norm_num

/-- Both choices of slope and compression loss work on the larger exponent
window [5,6.21]. No lower bound on z apart from strict positivity is used. -/
theorem mid_short_coefficients (hp : p ∈ Icc (5:ℝ) 6.21)
    (hz : z ∈ Ioc (0:ℝ) (1/2))
    (hM : M = 0.377 ∧ loss = 1.45 ∨ M = 0.431 ∧ loss = 1.38) :
    z^p ∈ Ioc (0:ℝ) (1/32) ∧
    0 ≤ midShortH p z ∧ z^p/13 < 1-midShortH p z ∧
    4.96 < midShortS p z*z^p ∧ midShortH₂ p z < 0.001 ∧
    midShortJ p z M loss < 3.37 ∧ 0 ≤ midShortD p z := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hz0 := hz.1
  have hγ : midShortGamma p ∈ Ioc (0:ℝ) 0.84 := by
    unfold midShortGamma
    constructor
    · rw [sub_pos, div_lt_iff₀ hp0]
      linarith only [hp.1]
    · rw [sub_le_comm, le_div_iff₀ hp0]
      linarith only [hp.2]
  have hZ : z^p ∈ Ioc (0:ℝ) (1/32) := by
    refine ⟨Real.rpow_pos_of_pos hz0 _, ?_⟩
    calc
      _ ≤ z^(5:ℝ) := Real.rpow_le_rpow_of_exponent_ge hz0 (hz.2.trans (by norm_num)) hp.1
      _ ≤ (1/2:ℝ)^(5:ℝ) := Real.rpow_le_rpow hz0.le hz.2 (by norm_num)
      _ = _ := by norm_num
  have hB : 59049 ≤ (0.818*11.48:ℝ)^p := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.1)
    norm_num
  obtain ⟨hh, ha, hs, hh₂⟩ := short_coefficients hγ hZ hB
  change z^p/13 < 1-midShortH p z at ha
  change midShortH₂ p z < 0.001 at hh₂
  refine ⟨hZ, hh, ha, hs, hh₂, ?_, ?_⟩
  · unfold midShortJ
    rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith only [ha, hh₂, hZ.1]
  · unfold midShortD
    have hα : (0:ℝ) ≤ 1-0.52 := by norm_num
    positivity

/-- Low-tail scalar budget, with the original overlap price A₀ (not A or Λ).
The first pair (M,loss) serves n ≥ 11, the second n = 10. -/
theorem mid_short_tail (hp : p ∈ Icc (5:ℝ) 6.21)
    (hz : z ∈ Ioc (0:ℝ) (1/2))
    (hM : M = 0.377 ∧ loss = 1.45 ∨ M = 0.431 ∧ loss = 1.38)
    (hb : b ∈ Ioc (0:ℝ) 1) :
    let a := 1-midShortH p z
    let C := min (2*Real.log 2/0.173*(1-b)) (-2*Real.log b)
    max 0 (demand (1+M) a (midShortD p z*b) - a*C) ≤
      midShortS p z-midShortJ p z M loss := by
  obtain ⟨hZ, hh, ha, hs, _, hJ, hD⟩ := mid_short_coefficients hp hz hM
  have hF : 1+M ∈ Icc (1:ℝ) 1.431 := by
    rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  exact short_budget hZ ha (sub_le_self _ hh) hF hD hs hJ hb

end JointEntropy
end
