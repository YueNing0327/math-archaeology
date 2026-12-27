import JointEntropy.PairDefs
import JointEntropy.PairProfile
import JointEntropy.PairDelta
import JointEntropy.PairCurve
import JointEntropy.PairRectangle

/-! Uncrossing arbitrary measurable finite sections with a directional loss.
The block grown first is precisely A \ B, so its length s, not the length
of the union or an independent copy, is charged once. -/
open MeasureTheory Set
namespace JointEntropy.Pairing
variable {A B : Set ℝ} {P : Plan} {φ m w : ℝ → ℝ}

private theorem unit_curve (hc : Controlled P φ m) (hA : MeasurableSet A)
    (hf : volume A ≠ ⊤) (hw : IntegrableOn w A) :
    ∃ g, Profile P 1 g ∧ ∀ x, curve φ w A x = volume.real A * g x := by
  rcases (measureReal_nonneg (μ := volume) (s := A)).eq_or_lt with h|h
  · have hzero := (measureReal_eq_zero_iff hf).mp h.symm
    have hm : volume (Ioo (0:ℝ) 1) ≠ ⊤ := measure_Ioo_lt_top.ne
    have hu := curve_profile hc measurableSet_Ioo hm (integrableOn_const (C := (0:ℝ)) hm)
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one] at hu
    refine ⟨_, hu, fun x => ?_⟩
    rw [curve, Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, ← h, zero_mul]
  · have hu := (curve_profile hc hA hf hw).smul (inv_pos.mpr h).le
    rw [inv_mul_cancel₀ h.ne'] at hu
    exact ⟨_, hu, fun x => (mul_inv_cancel_left₀ h.ne' _).symm⟩

private theorem block_data (hc : Controlled P φ m) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : volume B ≠ ⊤) (hw : IntegrableOn w B) (h : A ⊆ B) :
    ∃ (a s : ℝ) (g : ℝ → ℝ), Step P a ∧ 0 ≤ s ∧ Profile P 1 g ∧
      volume.real B = volume.real A + s ∧ feeAt P.d B = feeAt P.d A + a*s ∧
      ∀ x, curve φ w B x = curve φ w A x + s*g x := by
  obtain ⟨a, ha, he⟩ := delta_step P hA hB hf h
  obtain ⟨g,hg,hg'⟩ := unit_curve hc (hB.diff hA) (measure_ne_top_of_subset sdiff_subset hf)
    (hw.mono_set sdiff_subset)
  refine ⟨a,volume.real B-volume.real A,g,ha,sub_nonneg.mpr (measureReal_mono h hf),
    hg,by ring,he,fun x => ?_⟩
  have hh : curve φ w (B \ A) x = curve φ w B x - curve φ w A x :=
    setIntegral_sdiff hA (curve_integrable hc hB hf hw x) h
  rw [hg', measureReal_sdiff h hA hf] at hh
  linarith only [hh]

theorem total_pair (hc : Controlled P φ m)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hf : volume A ≠ ⊤) (hf' : volume B ≠ ⊤)
    (hw : IntegrableOn w A) (hw' : IntegrableOn w B) :
    total P φ w A + total P φ w B ≤ total P φ w (A ∪ B) + total P φ w (A ∩ B) + P.μ * volume.real (A \ B) := by
  have hC := hA.inter hB
  have hD := hA.union hB
  have hfc : volume (A ∩ B) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  have hfd := measure_union_ne_top hf hf'
  obtain ⟨a,s,g,ha,hs,hg,h₁,h₂,h₃⟩ := block_data hc hC hA hf hw inter_subset_left
  obtain ⟨b,t,j,hb,ht,hj,h₄,h₅,h₆⟩ := block_data hc hC hB hf' hw' inter_subset_right
  have h₇ : volume.real (A ∪ B) = volume.real (A ∩ B) + s + t := by
    linarith only [measureReal_union_add_inter hB hf hf', h₁, h₄]
  have h₈ : feeAt P.d (A ∪ B) ≤ feeAt P.d (A ∩ B) + a*s + b*t := by
    linarith only [delta_submod P hA hB hf hf', h₂, h₅]
  have h₉ : curve φ w (A ∪ B) = fun z => curve φ w (A ∩ B) z + s*g z + t*j z := by
    funext x
    have hs₁ : curve φ w ((A ∪ B) \ A) x = curve φ w (A ∪ B) x - curve φ w A x :=
      setIntegral_sdiff hA (curve_integrable hc hD hfd (hw.union hw') x) subset_union_left
    have hs₂ : curve φ w (B \ (A ∩ B)) x = curve φ w B x - curve φ w (A ∩ B) x :=
      setIntegral_sdiff hC (curve_integrable hc hB hf' hw' x) inter_subset_right
    rw [show (A ∪ B) \ A = B \ (A ∩ B) by ext; simp] at hs₁
    linarith only [hs₁,hs₂,h₃ x,h₆ x]
  have hsa := delta_valid P hA hf
  have htb := delta_valid P hB hf'
  have hdu := delta_valid P hD hfd
  rw [h₁,h₂] at hsa
  rw [h₄,h₅] at htb
  rw [h₇] at hdu
  have hloss : volume.real (A \ B) = s := by
    have he := measureReal_inter_add_sdiff hB hf
    linarith only [he,h₁]
  unfold total
  rw [h₁, h₂, funext h₃, h₄, h₅, funext h₆, h₇, h₉, hloss]
  exact block_ineq (curve_profile hc hC hfc (hw.mono_set inter_subset_left)) hg hj
    (delta_valid P hC hfc) ha hb hs ht hsa htb hdu h₈

end JointEntropy.Pairing
