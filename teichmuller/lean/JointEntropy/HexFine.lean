import JointEntropy.HexFineBase
import JointEntropy.HexFineY
import JointEntropy.HexFineEnvelope

/-! six-small-slope.md. Clip the second slope before discarding the
prefix correction; a rise of the actual slope is harmless. Integrate
the resulting sharp bound with the same shift on all old cells. -/
open MeasureTheory Set Real
namespace JointEntropy.Hex

theorem offset_fine {u y Y a b e : ℝ}
    (hu : u ∈ Icc 0 (log 2)) (hy : 0 ≤ y) (hY : y ≤ Y) (hshift : b-a=shift y u)
    (he : e ∈ Icc 0 (log 2+0.157)) (hpos : 0 ≤ 1+0.157+u+Y-(b-a)-e) :
    (1+0.157+u-e)*offset a - exp (-Y)*(1+0.157+u+Y-(b-a)-e)*offset b ≤
      Y+sixD u y (shift y u) := by
  let n := min (offset a) (offset b)
  have hn : n ∈ Icc (0:ℝ) 1.0472 :=
    ⟨le_min (price_extra a).1 (price_extra b).1, (min_le_left _ _).trans (price_extra a).2⟩
  have hS : 1+0.157+u ≤ 1.851 := by linarith only [hu.2, log_two_lt_d9]
  have hΔ : 0 ≤ b-a := by rw [hshift]; exact (fine_shift_bounds hu hy).1
  have h₁ := mul_le_mul_of_nonneg_left (show n ≤ offset b from min_le_right _ _)
    (mul_nonneg (exp_pos (-Y)).le hpos)
  have h₂ : exp (-Y)*n ≤ offset a :=
    (mul_le_of_le_one_left hn.1 (exp_le_one_iff.mpr (neg_nonpos.mpr (hy.trans hY)))).trans
      (min_le_left _ _)
  have h₃ := y_drop hS hΔ hy hY hn
  have h₄ := old_slope_at_match hu hy hshift
  unfold n at h₁ h₂ h₃
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ he.1, h₃, h₄]

theorem price_fine (ξ : ℝ) : Fine 1 (fun x => price (x+ξ)) := by
  intro u y Y a b e hu hy hY hshift he hpos
  rw [(shifted_deriv ξ a).deriv, (shifted_deriv ξ b).deriv,
    add_sub_cancel_left, add_sub_cancel_left, one_mul]
  simpa only [add_sub_add_right_eq_sub] using
    offset_fine (a := a+ξ) (b := b+ξ) hu hy hY
      (by rw [add_sub_add_right_eq_sub, hshift]) he
      (by rw [add_sub_add_right_eq_sub]; exact hpos)

variable {A : Set ℝ} {w : ℝ → ℝ}

open Pairing in
private theorem curve_diff {P : Plan} {φ m : ℝ → ℝ}
    (hc : Controlled P φ m) (hA : MeasurableSet A)
    (hfa : volume A ≠ ⊤) (hw : IntegrableOn w A) (t : ℝ) :
    IntegrableOn (fun y => m (t+w y)) A ∧
    HasDerivAt (curve φ w A) (volume.real A + ∫ y in A, m (t+w y)) t := by
  have hi := fun u => (curve_integrable hc hA hfa hw u).integrable
  have hmc : Continuous (fun u => 1 + m u) := continuous_const.add hc.1
  have ht : Integrable (fun y => t+w y) (volume.restrict A) :=
    (integrableOn_const hfa).integrable.add hw.integrable
  have hb (u : ℝ) : ‖1 + m u‖ ≤ 1+P.M := by
    rw [Real.norm_of_nonneg (add_nonneg zero_le_one (hc.2.2.1 u).1)]
    exact add_le_add_right (hc.2.2.1 u).2 _
  have hd (y u : ℝ) : HasDerivAt (fun x => φ (x+w y)) (1 + m (u+w y)) u := by
    simpa only [Function.comp_def, mul_one] using
      (hc.2.1 (u+w y)).comp u ((hasDerivAt_id' u).add_const (w y))
  obtain ⟨hI,hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => φ (x+w y)) (F' := fun x y => 1 + m (x+w y))
    (bound := fun _ => 1+P.M) (x₀ := t) (s := univ) Filter.univ_mem
    (.of_forall fun x => (hi x).aestronglyMeasurable) (hi t)
    (hmc.comp_aestronglyMeasurable ht.aestronglyMeasurable)
    (.of_forall fun y u _ => hb (u+w y)) (integrableOn_const hfa)
    (.of_forall fun y u _ => hd y u)
  have hone : Integrable (fun _ => (1:ℝ)) (volume.restrict A) := integrableOn_const hfa
  have he : Integrable (fun y => m (t+w y)) (volume.restrict A) := by
    convert hI.sub hone using 1
    funext y
    exact (add_sub_cancel_left (1:ℝ) _).symm
  rw [integral_add hone he, setIntegral_const, smul_eq_mul, mul_one] at hD
  exact ⟨he, hD⟩

theorem curve_fine (hA : MeasurableSet A) (hfa : volume A ≠ ⊤)
    (hw : IntegrableOn w A) :
    Fine (volume.real A) (Pairing.curve price w A) := by
  intro u y Y a b e hu hy hY hshift he hpos
  let x := 1+0.157+u-e
  let r := exp (-Y)*(1+0.157+u+Y-(b-a)-e)
  have hd := curve_diff controlled hA hfa hw
  have ha := (hd a).1.integrable.const_mul x
  have hb := (hd b).1.integrable.const_mul r
  have hi : (∫ v in A, x*offset (a+w v) - r*offset (b+w v)) ≤
      ∫ _ in A, Y+sixD u y (shift y u) := by
    refine integral_mono (ha.sub hb) (integrableOn_const hfa) ?_
    intro v
    unfold x r
    simpa only [add_sub_add_right_eq_sub] using
      offset_fine (a := a+w v) (b := b+w v) hu hy hY
        (by rw [add_sub_add_right_eq_sub, hshift]) he
        (by rw [add_sub_add_right_eq_sub]; exact hpos)
  rw [integral_sub ha hb, integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul] at hi
  rw [(hd a).2.deriv, (hd b).2.deriv, add_sub_cancel_left, add_sub_cancel_left]
  exact hi

end JointEntropy.Hex
