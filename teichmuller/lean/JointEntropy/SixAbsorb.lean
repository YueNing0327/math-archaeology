import JointEntropy.PositivePrice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Small relative price in six-small.md §6.1. The term u in (4) is kept.
The scale estimates are proved for the larger interval 7 ≤ p ≤ 8. The
pointwise proof uses only nonnegativity and monotonicity of B, not its
numerical slope tables. It does not construct the paired backgrounds.
-/

noncomputable section
namespace JointEntropy
open Real Set

variable {B : ℝ → ℝ} {n u t T ξ k ℓ y g Z γ : ℝ}

def sixP (B : ℝ → ℝ) (x : ℝ) := positivePrice 2.0472 x - B (-x)

def sixK (k : ℝ) := k * exp (-2 * log 2 / k)

def sixW (k : ℝ) := (k-1) * (log (1-1/k) + 2*log 2/k)

def sixD (u y T : ℝ) :=
  (1+0.157+u)*1.0472 - y - exp (-y) * (1 + exp (-y)*(0.157+u)) *
    max 0 (max (1.0472-0.52*T) (1.0472-0.067-0.38*T))

/-- The unrelaxed cost (4), after division by h v. -/
def sixEnergy (B : ℝ → ℝ) (n u t T ξ k y g s₀ d₀ b Cb Q : ℝ) :=
  2 + 0.157 + 2.0472*sixW k - s₀ +
    (1+0.157+u)*1.0472 + u - t + n*sixD u y T + (1+n)*sixP B (-t) - n*sixP B (T-t) -
    (1+n)*g*Q + g*k*(1 + ξ + positivePrice 2.0472 ξ) -
    (g+d₀*b)*sixK k*exp ξ - g*Cb

/-- Audit §3: u-t (not merely -t) is absorbed in ξ₊. It is enough that
the negative price be monotone and nonnegative. -/
theorem six_absorb (hm : Monotone B) (hB : ∀ x, 0 ≤ B x)
    (hn : 0 ≤ n) (hu : 0 ≤ u) (hT : 0 ≤ T)
    (hl : ℓ ∈ Ioc (0:ℝ) 1) (ht : t = -log ℓ + u - ξ) :
    u - t + (1+n)*sixP B (-t) - n*sixP B (T-t) ≤ 2.0472*max ξ 0 := by
  have hF : (1:ℝ) ≤ 2.0472 := by norm_num
  have h₁ : u - t ≤ max ξ 0 := by
    linarith only [ht, log_nonpos hl.1.le hl.2, le_max_left ξ 0]
  have h₂ : -t ≤ max ξ 0 := by linarith only [h₁, hu]
  have h₃ : sixP B (-t) ≤ sixP B (T-t) := by
    have h : -t ≤ T-t := by linarith only [hT]
    exact sub_le_sub (positivePrice_mono hF h) (hm (neg_le_neg h))
  have h₄ := positivePrice_slope_le hF (le_max_right ξ 0)
  rw [positivePrice_zero] at h₄
  have h₅ : sixP B (-t) ≤ 1.0472*max ξ 0 := by
    unfold sixP
    linarith only [hB (- -t), h₄, positivePrice_mono hF h₂]
  linarith only [h₁, h₅, mul_le_mul_of_nonneg_left h₃ hn]

/-- Nothing else in the old-slope part needs another copy of u. -/
theorem six_old_lt_twenty (hn : n ∈ Icc (0:ℝ) 9) (hu : u ∈ Icc 0 (log 2))
    (hy : 0 ≤ y) (T : ℝ) :
    (1+0.157+u)*1.0472 + n*sixD u y T < 20 := by
  have hu₀ := hu.1
  have h : sixD u y T ≤ (1+0.157+u)*1.0472 := by
    unfold sixD
    exact (sub_le_self _ (mul_nonneg (by positivity) (le_max_left _ _))).trans (sub_le_self _ hy)
  have h' : (1+0.157+u)*1.0472 < 2 := by linarith only [hu.2, log_two_lt_d9]
  linarith only [h', hn.2, mul_le_mul_of_nonneg_left (h.trans h'.le) hn.1]

private theorem six_W_le (hk : 2 ≤ k) : sixW k ≤ 2*log 2-1 := by
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < 1-1/k := sub_pos.mpr ((div_lt_one hk₀).mpr (by linarith))
  have h := log_le_sub_one_of_pos hk₁
  unfold sixW
  calc
    _ ≤ (k-1) * ((1-1/k-1) + 2*log 2/k) :=
      mul_le_mul_of_nonneg_left (add_le_add_left h _) (by linarith)
    _ = (2*log 2-1) * ((k-1)/k) := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by linarith only [log_two_gt_d9])
      ((div_le_one hk₀).mpr (by linarith))


/-- §6.1: the exponential tangent for the high branch is taken at
log F + log(1+1/G), where G = gk. No maximizer is assumed to exist. -/
private theorem six_label (ξ : ℝ) {G a : ℝ} (hG : 0 < G) (ha : 0 ≤ a) :
    2.0472 * max ξ 0 + G * (1+ξ+positivePrice 2.0472 ξ - exp (ξ-a)) ≤
      2.0472 * (log 2.0472 + (1+G)*a + log (1+1/G)) := by
  have hF : (1:ℝ) ≤ 2.0472 := by norm_num
  have hF₀ := zero_lt_one.trans_le hF
  have hL : 0 ≤ log (1+1/G) := log_nonneg (le_add_of_nonneg_right (by positivity))
  rcases le_or_gt ξ (log 2.0472) with hξ | hξ
  · have he := add_one_le_exp (-a)
    have h₁ : exp ξ - exp (ξ-a) ≤ 2.0472*a := by
      rw [sub_eq_add_neg ξ a, exp_add]
      linarith only [mul_le_mul_of_nonneg_left he (exp_pos ξ).le,
        mul_le_mul_of_nonneg_right ((le_log_iff_exp_le hF₀).mp hξ) ha]
    have h₂ : 1+ξ+positivePrice 2.0472 ξ - exp (ξ-a) ≤ 2.0472*a := by
      linarith only [h₁, positivePrice_le_exp hF ξ]
    have h₃ : max ξ 0 ≤ log 2.0472 := max_le hξ (log_nonneg hF)
    linarith only [h₃, hL, ha, mul_le_mul_of_nonneg_left h₂ hG.le]
  have hp : 0 < ξ := (log_pos (by norm_num : (1:ℝ) < 2.0472)).trans hξ
  have he := add_one_le_exp (ξ-a-(log 2.0472+log (1+1/G)))
  rw [exp_sub, exp_add, exp_log hF₀, exp_log (by positivity : 0 < 1+1/G),
    le_div_iff₀ (by positivity)] at he
  have he' := mul_le_mul_of_nonneg_left he hG.le
  rw [show G*((ξ-a-(log 2.0472+log (1+1/G))+1)*(2.0472*(1+1/G))) =
      (ξ-a-(log 2.0472+log (1+1/G))+1)*2.0472*(G+1) by field_simp] at he'
  have h₁ : G * log (1+1/G) ≤ 1 := by
    have h := log_le_sub_one_of_pos (by positivity : 0 < 1+1/G)
    linarith only [mul_le_mul_of_nonneg_left h hG.le, mul_div_cancel₀ 1 hG.ne']
  rw [max_eq_left hp.le, positivePrice, ite_eq_right hp.not_ge, ite_eq_right hξ.not_ge]
  linarith only [he', h₁]

private theorem six_label_small (ξ : ℝ) (hk : 2 ≤ k)
    (hZ : Z ∈ Ioc (0:ℝ) (1/7)) (hg : g ∈ Icc (Z/24) (1/7)) :
    2.0472 * max ξ 0 + g*k*(1+ξ+positivePrice 2.0472 ξ) - g*sixK k*exp ξ ≤
      6 + 2.1 * log (13/Z) := by
  have hZ₀ := hZ.1
  have hg₀ : 0 < g := by linarith only [hg.1, hZ₀]
  have hk₀ : 0 < k := by linarith only [hk]
  have hGK := mul_pos hg₀ hk₀
  have hc : 0 < log 2 := log_pos (by norm_num)
  have h := six_label ξ hGK (by positivity : 0 ≤ 2*log 2/k)
  have h₁ : (1+g*k)*(2*log 2/k) ≤ 0.9 := by
    rw [show (1+g*k)*(2*log 2/k) = (2*log 2/k) + g*(2*log 2) by field_simp]
    have hr : 2*log 2/k ≤ 0.7 := (div_le_iff₀ hk₀).mpr (by linarith only [hk, log_two_lt_d9])
    linarith only [hr, mul_le_mul_of_nonneg_right hg.2 (by positivity : 0 ≤ 2*log 2), log_two_lt_d9]
  have h₂ : 1+1/(g*k) ≤ 13/Z := by
    have h₀ : Z/12 ≤ g*k := by
      linarith only [hg.1, mul_le_mul_of_nonneg_left hk hg₀.le]
    have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity) h₀
    apply le_trans (add_le_add_right hi 1)
    rw [show 1/(Z/12) = 12/Z by field_simp]
    field_simp
    linarith only [hZ.2]
  have h₃ := log_le_log (by positivity) h₂
  have h₄ := log_nonneg (by linarith only [show 0 ≤ 1/(g*k) by positivity] :
    1 ≤ 1+1/(g*k))
  rw [sixK]
  rw [show exp (ξ-2*log 2/k) = exp ξ * exp (-2*log 2/k) by
    rw [sub_eq_add_neg, exp_add, neg_mul, neg_div]] at h
  linarith only [h, h₁, h₃, h₄, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2.0472)]

/-- A single tangent after removing log(91) suffices up to Z = 1/7. -/
private theorem six_margin (hZ : Z ∈ Ioc (0:ℝ) (1/7)) :
    29 + 2.1*log (13/Z) < 6/Z := by
  have hZ₀ := hZ.1
  have h₁ : log 91 < 4.9 := by
    have hm := log_le_log (by norm_num : (0:ℝ) < 91) (by norm_num : (91:ℝ) ≤ 2^7)
    rw [log_pow] at hm
    norm_num at hm
    linarith only [hm, log_two_lt_d9]
  have h₂ : log (13/Z) ≤ log 91 + ((1/7)/Z - 1) := by
    rw [show 13/Z = 91*((1/7)/Z) by ring, log_mul (by norm_num) (by positivity)]
    exact add_le_add_right (log_le_sub_one_of_pos (by positivity)) _
  have h₃ := mul_le_mul_of_nonneg_left h₂ hZ₀.le
  rw [mul_add, mul_sub, mul_div_cancel₀ _ hZ₀.ne'] at h₃
  rw [lt_div_iff₀ hZ₀]
  linarith only [h₃, hZ.2, mul_le_mul_of_nonneg_left h₁.le hZ₀.le]

/-- §6.1, pointwise and uniform in k. Q, d₀b and Cb are only used
through their signs; in particular, no lower bound on b is needed. -/
theorem six_energy_small {s₀ d₀ b Cb Q : ℝ}
    (hm : Monotone B) (hB : ∀ x, 0 ≤ B x) (hn : n ∈ Icc (0:ℝ) 9)
    (hu : u ∈ Icc 0 (log 2)) (hT : 0 ≤ T) (hy : 0 ≤ y)
    (hl : ℓ ∈ Ioc (0:ℝ) 1) (ht : t = -log ℓ + u - ξ) (hk : 2 ≤ k)
    (hZ : Z ∈ Ioc (0:ℝ) (1/7)) (hg : g ∈ Icc (Z/24) (1/7)) (hs : 6/Z ≤ s₀)
    (hQ : 0 ≤ Q) (hd : 0 ≤ d₀*b) (hC : 0 ≤ Cb) :
    sixEnergy B n u t T ξ k y g s₀ d₀ b Cb Q < 0 := by
  have hg₀ : 0 ≤ g := by linarith only [hZ.1, hg.1]
  have hK : 0 ≤ sixK k := mul_nonneg (by linarith) (exp_pos _).le
  have hn₀ := hn.1
  unfold sixEnergy
  linarith only [six_absorb hm hB hn.1 hu.1 hT hl ht, six_old_lt_twenty hn hu hy T,
    six_W_le hk, log_two_lt_d9, six_label_small ξ hk hZ hg, six_margin hZ, hs,
    mul_nonneg (mul_nonneg hd hK) (exp_pos ξ).le, mul_nonneg hg₀ hC,
    show 0 ≤ (1+n)*g*Q by positivity]

/-- An elementary rational majorant. Comparing logarithmic derivatives
avoids the integral representation of h. -/
private theorem six_rpow_bound (hγ : γ ∈ Ioc (0:ℝ) (7/8)) (hZ : Z ∈ Ioc (0:ℝ) (1/7)) :
    (1+Z)^γ ≤ (1+(γ+1/24)*Z)/(1+Z/24) := by
  let A (x : ℝ) := 1+(γ+1/24)*x
  let C (x : ℝ) := 1+x/24
  let F (x : ℝ) := log (A x) - log (C x) - γ*log (1+x)
  let D (x : ℝ) := γ*((1+x)-A x*C x)/(A x*C x*(1+x))
  have hg := hγ.1
  have hA (x : ℝ) (hx : 0 ≤ x) : 0 < A x := by unfold A; positivity
  have hC (x : ℝ) (hx : 0 ≤ x) : 0 < C x := by unfold C; positivity
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt F (D x) x := by
    have hid := hasDerivAt_id' x
    have h₁ := ((hid.const_mul (γ+1/24)).const_add 1).log (hA x hx).ne'
    have h₂ := ((hid.div_const 24).const_add 1).log (hC x hx).ne'
    have h₃ := (hid.const_add 1).log (by positivity : 1+x ≠ 0)
    convert (h₁.sub h₂).sub (h₃.const_mul γ) using 1
    unfold D A C
    field_simp
    ring
  have hm : MonotoneOn F (Icc 0 Z) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Icc _ _)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hx₀, hx₁⟩ := interior_subset hx
    have hx₂ : (γ+1/24)*x ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hγ.2 hx₀, hx₁, hZ.2]
    have hprod : A x*C x ≤ 1+x := by
      unfold A C
      linarith only [mul_le_mul_of_nonneg_right hγ.2 hx₀,
        mul_le_mul_of_nonneg_right hx₂ hx₀, hx₀]
    exact div_nonneg (mul_nonneg hg.le (sub_nonneg.mpr hprod))
      (mul_nonneg (mul_nonneg (hA x hx₀).le (hC x hx₀).le) (by positivity))
  have h := hm (left_mem_Icc.mpr hZ.1.le) (right_mem_Icc.mpr hZ.1.le) hZ.1.le
  rw [show F 0 = 0 by simp [F, A, C]] at h
  rw [rpow_def_of_pos (by linarith [hZ.1] : 0 < 1+Z),
    ← le_log_iff_exp_le (div_pos (hA Z hZ.1.le) (hC Z hZ.1.le)),
    log_div (hA Z hZ.1.le).ne' (hC Z hZ.1.le).ne', mul_comm]
  exact sub_nonneg.mp h

def sixH (Z γ : ℝ) := ((1+Z)^γ - 1)/(γ*Z)

private theorem six_H_bounds (hγ : γ ∈ Ioc (0:ℝ) (7/8)) (hZ : Z ∈ Ioc (0:ℝ) (1/7)) :
    1/(1+Z) ≤ sixH Z γ ∧ sixH Z γ ≤ 1/(1+Z/24) := by
  have hg := hγ.1
  have hz := hZ.1
  unfold sixH
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < γ*Z), rpow_def_of_pos (by positivity : 0 < 1+Z)]
    have hlog := one_sub_inv_le_log_of_pos (by positivity : 0 < 1+Z)
    have h₁ : 1/(1+Z)*(γ*Z) = (1-(1+Z)⁻¹)*γ := by field_simp; ring
    rw [h₁]
    linarith only [mul_le_mul_of_nonneg_right hlog hg.le, add_one_le_exp (log (1+Z)*γ)]
  · rw [div_le_div_iff₀ (by positivity : 0 < γ*Z) (by positivity : 0 < 1+Z/24)]
    have h := (le_div_iff₀ (by positivity : 0 < 1+Z/24)).mp (six_rpow_bound hγ hZ)
    linarith only [h]

variable {z p : ℝ}

/-- All scale estimates needed by the scalar elimination, including the
income term at the actual physical scale .65·11.70. -/
theorem six_small_scales (hp : p ∈ Icc (7:ℝ) 8) (hz : z ∈ Ioc (0:ℝ) 0.75) :
    let Z := z^p
    let γ := 1-1/p
    let h := sixH Z γ
    let g := (1-h)/h
    let X := (1+1/Z)^γ
    let s₀ := (0.65*11.70*X/z-1/Z)/h
    Z ∈ Ioc (0:ℝ) (1/7) ∧ 0 < h ∧ g ∈ Icc (Z/24) (1/7) ∧ 6/Z ≤ s₀ := by
  intro Z γ h g X s₀
  have hp₀ : 0 < p := by linarith only [hp.1]
  have hz₀ := hz.1
  have hZ₀ : 0 < Z := rpow_pos_of_pos hz₀ _
  have hZ : Z ∈ Ioc (0:ℝ) (1/7) := by
    refine ⟨hZ₀, ?_⟩
    calc
      _ ≤ z ^ ((7:ℕ):ℝ) := rpow_le_rpow_of_exponent_ge hz₀
        (by linarith only [hz.2]) (by norm_num; exact hp.1)
      _ = z^7 := rpow_natCast _ _
      _ ≤ 0.75^7 := pow_le_pow_left₀ hz₀.le hz.2 _
      _ ≤ _ := by norm_num
  have hγ : γ ∈ Ioc (0:ℝ) (7/8) := by
    unfold γ
    have h₁ : 1/p < 1 := (div_lt_one hp₀).mpr (by linarith only [hp.1])
    have h₂ : 1/8 ≤ 1/p := div_le_div_of_nonneg_left zero_le_one hp₀ hp.2
    constructor <;> linarith only [h₁, h₂]
  obtain ⟨h₁, h₂⟩ := six_H_bounds hγ hZ
  have hh : 0 < h := lt_of_lt_of_le (by positivity) h₁
  have h₃ := (div_le_iff₀ (by positivity : 0 < 1+Z)).mp h₁
  have h₄ := (le_div_iff₀ (by positivity : 0 < 1+Z/24)).mp h₂
  refine ⟨hZ, hh, ⟨?_, ?_⟩, ?_⟩
  · apply (le_div_iff₀ hh).mpr
    unfold h
    linarith only [h₄]
  · apply le_trans _ hZ.2
    apply (div_le_iff₀ hh).mpr
    unfold h
    linarith only [h₃]
  have hX : z/Z ≤ X := by
    have he : Z^γ = Z/z := by
      unfold Z γ
      rw [← rpow_mul hz₀.le, show p*(1-1/p) = p-1 by field_simp, rpow_sub_one hz₀.ne']
    have hcomp : (1/Z)^γ ≤ X :=
      rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one) hγ.1.le
    rw [one_div, inv_rpow hZ₀.le, he, inv_div] at hcomp
    exact hcomp
  have h₅ : 1/Z ≤ X/z := by
    rw [le_div_iff₀ hz₀, div_mul_eq_mul_div, one_mul]
    exact hX
  have hh' : h ≤ 1 := h₂.trans
    (div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity))
  apply (le_div_iff₀ hh).mpr
  refine (mul_le_of_le_one_right (by positivity : 0 ≤ 6/Z) hh').trans ?_
  rw [show 0.65*11.70*X/z = 0.65*11.70*(X/z) by ring, show 6/Z = 6*(1/Z) by ring]
  linarith only [h₅, show 0 ≤ 1/Z by positivity]

/-- The complete small-z pointwise inequality (4), with the physical
constants and all prices at their stated values. Only signs are needed
for the shared gap Q and the overlap credit Cb. No compact-strip
certificate or assumption on the final entropy deficit is used. -/
theorem six_small {b : ℝ} (hm : Monotone B) (hB : ∀ x, 0 ≤ B x)
    (hp : p ∈ Icc (7:ℝ) 8) (hz : z ∈ Ioc (0:ℝ) 0.75)
    (hn : n ∈ Icc (0:ℝ) 9) (hu : u ∈ Icc 0 (log 2)) (hy : 0 ≤ y)
    (hl : ℓ ∈ Ioc (0:ℝ) 1) (hb : b ∈ Ioc (0:ℝ) 1) (hk : 2 ≤ k) (ξ : ℝ) :
    let Z := z^p
    let γ := 1-1/p
    let h := sixH Z γ
    let g := (1-h)/h
    let X := (1+1/Z)^γ
    let s₀ := (0.65*11.70*X/z-1/Z)/h
    let d₀ := (1-0.65)*X/h
    let Cb := min (2*log 2/0.157*(1-b)) (-2*log b)
    let Q := max 0 (ℓ*u/b - 0.157)
    let t := -log ℓ+u-ξ
    let T := y+(1+0.157+u)-(1+exp (-y)*(0.157+u))
    sixEnergy B n u t T ξ k y g s₀ d₀ b Cb Q < 0 := by
  intro Z γ h g X s₀ d₀ Cb Q t T
  obtain ⟨hZ, hh, hg, hs⟩ := six_small_scales hp hz
  have hT : 0 ≤ T := by
    have hr := exp_le_one_iff.mpr (neg_nonpos.mpr hy)
    unfold T
    linarith only [hy, mul_le_mul_of_nonneg_right hr (by linarith [hu.1] : 0 ≤ 0.157+u)]
  have hX : 0 ≤ X := by
    have hZ₀ : 0 < Z := hZ.1
    unfold X
    positivity
  have hC : 0 ≤ Cb := le_min
    (mul_nonneg (by positivity) (sub_nonneg.mpr hb.2))
    (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (log_nonpos hb.1.le hb.2))
  exact six_energy_small hm hB hn hu hT hy hl rfl hk hZ hg hs (le_max_left _ _)
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hX) hh.le) hb.1.le) hC

end JointEntropy
end
