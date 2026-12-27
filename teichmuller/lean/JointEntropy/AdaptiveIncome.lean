import JointEntropy.AdaptiveHeight
import JointEntropy.AdaptiveCashBase
import JointEntropy.KernelBase

/-! A cutoff chosen separately at each power Z and line. We retain the
original height variable t throughout. Only the baseline integrand uses
the rescaled width η b, so neither depth nor the kernel term depends on η. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Adaptive

variable {d m : ℕ} {p Z η : ℝ}

private theorem shade_mono (hp : 1 < p) (hZ : 0 ≤ Z) :
    MonotoneOn (shade p Z) (Ici 0) := by
  intro r hr s _ hrs
  exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hZ (Real.rpow_nonneg hr p)))
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr hrs (zero_lt_one.trans hp).le) hZ) 1)
    (neg_nonpos.mpr (gamma_pos hp).le)) 1

private theorem shade_scale_lower (hp : 1 < p) {Z z r : ℝ}
    (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hr : r ∈ Icc 0 1) :
    r^p * shade p Z z ≤ shade p Z (r*z) := by
  have hs := mul_nonneg hZ (Real.rpow_nonneg hz p)
  have h := (disc_convex hp).2 (mem_Ici.mpr hs) (mem_Ici.mpr (le_refl (0:ℝ)))
    (Real.rpow_nonneg hr.1 p)
    (sub_nonneg.mpr (Real.rpow_le_one hr.1 hr.2 (zero_lt_one.trans hp).le)) (by ring)
  have h0 : disc p 0 = 1 := by simp [disc]
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h
  rw [shade, shade, Real.mul_rpow hr.1 hz, mul_left_comm Z]
  linarith only [h]

/-- Pointwise layer charge before averaging over the cube. -/
private theorem shade_layer (hp : 1 < p) (hZ : 0 ≤ Z) {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    b*shade p Z (min 1 (b/t)) - (1-disc p Z)*(b-a) -
      ((1-disc p Z)/gamma p)*(b*kernel p ((b-a)/b)) ≤ a*shade p Z (a/t) := by
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · have ha0 := le_antisymm (hab.trans hb.ge) ha
    simp [ha0, ← hb]
  let r := a/b
  let z := min 1 (b/t)
  have hr : r ∈ Icc 0 1 := ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩
  have hz : z ∈ Icc 0 1 := ⟨le_min zero_le_one (div_nonneg hb.le ht.le), min_le_left _ _⟩
  have hu : r*z ≤ a/t := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (b/t)) hr.1).trans_eq ?_
    unfold r
    field_simp
  have h1 : shade p Z z ≤ 1-disc p Z := by
    refine (shade_mono hp hZ hz.1 (mem_Ici.mpr zero_le_one) hz.2).trans_eq ?_
    rw [shade, Real.one_rpow, mul_one]
  have h2 := (shade_scale_lower hp hZ hz.1 hr).trans
    (shade_mono hp hZ (mul_nonneg hr.1 hz.1) (div_nonneg ha ht.le) hu)
  have hpay : ((1-disc p Z)/gamma p)*(b*kernel p ((b-a)/b)) =
      (1-disc p Z) * (a*(1-r^p)) := by
    have hq : 1-(b-a)/b = r := by unfold r; field_simp; ring
    have hbr : b*r = a := mul_div_cancel₀ _ hb.ne'
    rw [kernel, hq]
    change ((1-disc p Z)/gamma p)*(b*(gamma p*r*(1-r^p))) = _
    conv => rhs; rw [← hbr]
    have hg := gamma_pos hp
    field_simp
  have hcost : 0 ≤ b-a*r^p :=
    sub_nonneg.mpr ((mul_le_of_le_one_right ha
      (Real.rpow_le_one hr.1 hr.2 (zero_lt_one.trans hp).le)).trans hab)
  rw [hpay]
  calc
    _ = b*shade p Z z - (1-disc p Z)*(b-a*r^p) := by unfold z; ring
    _ ≤ b*shade p Z z - shade p Z z*(b-a*r^p) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right h1 hcost) _
    _ = a*(r^p * shade p Z z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 ha

private theorem scaled_layer (hp : 1 < p) (hZ : 0 ≤ Z) (hη : 0 < η) {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    let Y := Z/η^p
    b*shade p Y (min 1 (η*b/t)) - (1-disc p Y)*(b-a) -
      ((1-disc p Y)/gamma p)*(b*kernel p ((b-a)/b)) ≤ a*shade p Z (a/t) := by
  have h := shade_layer hp (div_nonneg hZ (Real.rpow_nonneg hη.le p)) ha hab (div_pos ht hη)
  have he : shade p (Z/η^p) (a/(t/η)) = shade p Z (a/t) := by
    rw [show a/(t/η) = η*(a/t) by field_simp, shade, shade,
      Real.mul_rpow hη.le (div_nonneg ha ht.le), ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hη _).ne']
  rw [he, show b/(t/η) = η*b/t by field_simp] at h
  exact h

/-- The pointwise line estimate holds for every positive scale. Only the
first term and the discount see that choice; the actual income does not. -/
theorem income_bound (hp : 1 < p) (hZ : 0 ≤ Z) (hη : 0 < η)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m) :
    let Y := Z/η^p
    η*(Y*disc p Y)*(frac (line E k x))^2 - (1-disc p Y)*depth E v k x -
      ((1-disc p Y)/gamma p)*gridT2 p E v k x ≤ income p Z E v k x := by
  intro Y
  let b := frac (line E k x)
  have hY : 0 ≤ Y := div_nonneg hZ (Real.rpow_nonneg hη.le p)
  have hb : 0 ≤ b := (frac_mem _).1
  obtain ⟨hi,he⟩ := shade_base hp hY (mul_nonneg hη.le hb)
  have h₁ := hi.const_mul b
  have h₂ := (depth_integrable E v k x).const_mul (1-disc p Y)
  have h₃ := (level_bill_integrable hp E v k x).const_mul ((1-disc p Y)/gamma p)
  have hstep := integral_mono_ae ((h₁.sub h₂).sub h₃) (income_integrable hp hZ E v k x)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hsplit := width_split E v k x t
      have hab := sub_nonneg.mp ((frac_mem _).1.trans hsplit.ge)
      have hs := scaled_layer hp hZ hη (frac_mem _).1 hab (mem_Ioi.mp ht)
      dsimp only at hs
      rw [hsplit] at hs
      exact hs)
  erw [integral_sub (h₁.sub h₂) h₃, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul, integral_const_mul, he] at hstep
  have ht : b*(η*b*(Y*disc p Y)) = η*(Y*disc p Y)*b^2 := by ring
  rw [ht] at hstep
  exact hstep

end JointEntropy.Grid.Adaptive
