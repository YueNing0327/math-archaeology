import JointEntropy.RefinedIncomeCharge
import JointEntropy.KernelBase

/-! Physical income against an arbitrary fitted kernel. The estimate
is pointwise in the scale, and uses the actual discount gap at the
clipped power instead of bounding it by a chord. -/
open MeasureTheory Set
namespace JointEntropy.Grid.Refined

variable {d m : ℕ} {p Z η : ℝ}

private theorem shade_mono (hp : 1 < p) (hZ : 0 ≤ Z) :
    MonotoneOn (shade p Z) (Ici 0) := by
  intro r hr s _ hrs
  exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hZ (Real.rpow_nonneg hr p)))
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr hrs (zero_lt_one.trans hp).le) hZ) 1)
    (neg_nonpos.mpr (gamma_pos hp).le)) 1

/-- At the infinite cutoff (encoded by η = 0) the scaled shadow
vanishes, and the fitted majorant will be tested only at y = 0. -/
private theorem shadow_le (hp : 1 < p) (hZ : 0 ≤ Z) (hη : 0 ≤ η) {a : ℝ} (ha : 0 ≤ a) :
    shade p (Z/η^p) (η*a) ≤ shade p Z a := by
  rcases hη.eq_or_lt with h|h
  · subst η
    have he : shade p (Z/(0:ℝ)^p) (0*a) = 0 := by
      simp [shade, disc, Real.zero_rpow (zero_lt_one.trans hp).ne']
    exact he.le.trans (shade_nonneg hp hZ ha)
  rw [shade, shade, Real.mul_rpow h.le ha, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos h _).ne']

private theorem scaled_layer (hp : 1 < p) (hZ : 0 ≤ Z) (hη : 0 ≤ η) {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) {K : ℝ → ℝ} (hk : Fits p (Z/η^p) K) :
    let Y := Z/η^p
    b*shade p Y (min 1 (η*b/t)) - (1-disc p Y)*(b-a) - b*K ((b-a)/b) ≤ a*shade p Z (a/t) := by
  intro Y
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · have ha0 := le_antisymm (hab.trans hb.ge) ha
    simp [ha0, ← hb]
  let r := a/b
  let z := min 1 (η*b/t)
  have hY : 0 ≤ Y := div_nonneg hZ (Real.rpow_nonneg hη p)
  have hr : r ∈ Icc 0 1 := ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩
  have hz : z ∈ Icc 0 1 :=
    ⟨le_min zero_le_one (div_nonneg (mul_nonneg hη hb.le) ht.le), min_le_left _ _⟩
  have hu : r*z ≤ η*(a/t) := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (η*b/t)) hr.1).trans_eq ?_
    unfold r
    field_simp
  have h₁ : shade p Y z ≤ 1-disc p Y := by
    refine (shade_mono hp hY hz.1 (mem_Ici.mpr zero_le_one) hz.2).trans_eq ?_
    rw [shade, Real.one_rpow, mul_one]
  have h₂ : shade p Y (r*z) ≤ shade p Z (a/t) :=
    (shade_mono hp hY (mul_nonneg hr.1 hz.1) (mul_nonneg hη (div_nonneg ha ht.le)) hu).trans
      (shadow_le hp hZ hη (div_nonneg ha ht.le))
  have hq : (b-a)/b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hab) hb.le, (div_le_one hb).mpr (sub_le_self _ ha)⟩
  have hy : Y*z^p ∈ Icc (0:ℝ) Y := ⟨mul_nonneg hY (Real.rpow_nonneg hz.1 p),
    mul_le_of_le_one_right hY (Real.rpow_le_one hz.1 hz.2 (zero_lt_one.trans hp).le)⟩
  have hgap : a*(shade p Y z - shade p Y (r*z)) ≤ b*K ((b-a)/b) := by
    have h := mul_le_mul_of_nonneg_left (hk.2.2 _ hq _ hy) hb.le
    have hbr : b*r = a := mul_div_cancel₀ _ hb.ne'
    rw [show 1-(b-a)/b = r by unfold r; field_simp; ring, ← mul_assoc, hbr] at h
    rw [shade, shade, Real.mul_rpow hr.1 hz.1, mul_comm (r^p) (z^p), ← mul_assoc Y]
    linarith only [h]
  change b*shade p Y z - _ - _ ≤ _
  linarith only [hgap, mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left h₂ ha]

/-- The same physical cash flow pays for any admissible majorant
and any nonnegative cutoff scale, including the self-only case. -/
theorem income_bound (hp : 1 < p) (hZ : 0 ≤ Z) (hη : 0 ≤ η)
    (E : Set (Cell d m)) (v : Cell d m → ℝ) (k : Fin d) (x : Cell d m)
    {K : ℝ → ℝ} (hk : Fits p (Z/η^p) K) :
    let Y := Z/η^p
    η*(Y*disc p Y)*(frac (line E k x))^2 - (1-disc p Y)*Adaptive.depth E v k x -
      gridCharge K E v k x ≤ Adaptive.income p Z E v k x := by
  intro Y
  let b := frac (line E k x)
  have hY : 0 ≤ Y := div_nonneg hZ (Real.rpow_nonneg hη p)
  have hb : 0 ≤ b := (frac_mem _).1
  obtain ⟨hi,he⟩ := shade_base hp hY (mul_nonneg hη hb)
  have h₁ := hi.const_mul b
  have h₂ := (Adaptive.depth_integrable E v k x).const_mul (1-disc p Y)
  have h₃ := (charge_integrable hk.1 hk.2.1 E v k x).integrable
  have hstep := integral_mono_ae ((h₁.sub h₂).sub h₃) (Adaptive.income_integrable hp hZ E v k x)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hsplit := width_split E v k x t
      have hab := sub_nonneg.mp ((frac_mem _).1.trans hsplit.ge)
      have hs := scaled_layer hp hZ hη (frac_mem _).1 hab (mem_Ioi.mp ht) hk
      dsimp only at hs
      rw [hsplit] at hs
      exact hs)
  erw [integral_sub (h₁.sub h₂) h₃, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul, he] at hstep
  have ht : b*(η*b*(Y*disc p Y)) = η*(Y*disc p Y)*b^2 := by ring
  rw [ht] at hstep
  exact hstep

end JointEntropy.Grid.Refined
