import JointEntropy.SeptFinePrice

/-! The derivative of the integrated excess is the average of the
shifted excess slopes. Thus a common pair of background displacements
pays its true pointwise drop, not the coarse profile constant. -/
open MeasureTheory Set
namespace JointEntropy.Sept

variable {q : ℝ} {A : Set ℝ} {w : ℝ → ℝ}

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

theorem curve_fine (hq : admissible q) (hA : MeasurableSet A) (hfa : volume A ≠ ⊤)
    (hw : IntegrableOn w A) :
    Fine (volume.real A) (Pairing.curve (Low.price (tariff hq)) w A) := by
  intro z x y a b h
  let m := Low.offset (tariff hq)
  have hd := curve_diff (controlled hq) hA hfa hw
  have hpair (v : ℝ) : Pairing.Pair (1/6) z x y (a+w v) (b+w v) :=
    ⟨h.hz, h.hx, h.hy, h.gap, add_le_add_left h.move _,
      by rw [add_sub_add_right_eq_sub]; exact h.displacement⟩
  have ha := (hd a).1.integrable.const_mul x
  have hb := (hd b).1.integrable.const_mul (Real.exp (-z)*y)
  have hi : (∫ v in A, x*m (a+w v) - Real.exp (-z)*y*m (b+w v)) ≤ ∫ _ in A, z+drop z :=
    integral_mono (ha.sub hb) (integrableOn_const hfa) fun v => offset_fine hq (hpair v)
  unfold m at hi
  rw [integral_sub ha hb, integral_const_mul, integral_const_mul,
    setIntegral_const, smul_eq_mul] at hi
  rw [(hd a).2.deriv, (hd b).2.deriv, add_sub_cancel_left, add_sub_cancel_left]
  exact hi

end JointEntropy.Sept
