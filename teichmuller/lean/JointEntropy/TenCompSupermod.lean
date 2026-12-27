import JointEntropy.TenCompRectangle
import JointEntropy.TenCompCurve
import JointEntropy.CompDelta

/-! Uncross arbitrary measurable horizontal sections directly. The
one-parameter interpolation is between averaged prices on whole blocks;
there is no assumption of attainment for any prefix, and no ordering
assumption on their labels. -/
open MeasureTheory Set
namespace JointEntropy.Ten.Comp
variable {A B : Set ℝ} {r : ℝ} {w : ℝ → ℝ}

private theorem unit_curve (hr : admissible r) (hA : MeasurableSet A)
    (hf : volume A ≠ ⊤) (hw : IntegrableOn w A) :
    ∃ g, Profile 1 g ∧ ∀ x, curve r w A x = volume.real A * g x := by
  rcases (measureReal_nonneg (μ := volume) (s := A)).eq_or_lt with h|h
  · have hzero := (measureReal_eq_zero_iff hf).mp h.symm
    have hm : volume (Ioo (0:ℝ) 1) ≠ ⊤ := measure_Ioo_lt_top.ne
    have hc := curve_profile hr measurableSet_Ioo hm (integrableOn_const (C := (0:ℝ)) hm)
    rw [Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one] at hc
    refine ⟨_, hc, fun x => ?_⟩
    rw [curve, Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, ← h, zero_mul]
  · have hc := (curve_profile hr hA hf hw).smul (inv_pos.mpr h).le
    rw [inv_mul_cancel₀ h.ne'] at hc
    exact ⟨_, hc, fun x => (mul_inv_cancel_left₀ h.ne' _).symm⟩

private theorem block_data (hr : admissible r) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hf : volume B ≠ ⊤) (hw : IntegrableOn w B) (h : A ⊆ B) :
    ∃ (a s : ℝ) (g : ℝ → ℝ), Step a ∧ 0 ≤ s ∧ Profile 1 g ∧
      volume.real B = volume.real A + s ∧ delta B = delta A + a*s ∧
      ∀ x, curve r w B x = curve r w A x + s*g x := by
  obtain ⟨a, ha, he⟩ := JointEntropy.Comp.delta_step hA hB hf h
  obtain ⟨g,hg,hg'⟩ := unit_curve hr (hB.diff hA) (measure_ne_top_of_subset sdiff_subset hf)
    (hw.mono_set sdiff_subset)
  refine ⟨a,volume.real B-volume.real A,g,ha,sub_nonneg.mpr (measureReal_mono h hf),
    hg,by ring,he,fun x => ?_⟩
  have hh : curve r w (B \ A) x = curve r w B x - curve r w A x :=
    setIntegral_sdiff hA (curve_integrable hr hB hf hw x) h
  rw [hg', measureReal_sdiff h hA hf] at hh
  linarith only [hh]

theorem total_supermod (hr : admissible r)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hf : volume A ≠ ⊤) (hf' : volume B ≠ ⊤)
    (hw : IntegrableOn w A) (hw' : IntegrableOn w B) :
    total r w A + total r w B ≤ total r w (A ∪ B) + total r w (A ∩ B) := by
  have hC := hA.inter hB
  have hD := hA.union hB
  have hfc : volume (A ∩ B) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  have hfd := measure_union_ne_top hf hf'
  obtain ⟨a,s,g,ha,hs,hg,h₁,h₂,h₃⟩ := block_data hr hC hA hf hw inter_subset_left
  obtain ⟨b,t,j,hb,ht,hj,h₄,h₅,h₆⟩ := block_data hr hC hB hf' hw' inter_subset_right
  have h₇ : volume.real (A ∪ B) = volume.real (A ∩ B) + s + t := by
    linarith only [measureReal_union_add_inter hB hf hf', h₁, h₄]
  have h₈ : delta (A ∪ B) ≤ delta (A ∩ B) + a*s + b*t := by
    linarith only [JointEntropy.Comp.delta_submod hA hB hf hf', h₂, h₅]
  have h₉ : curve r w (A ∪ B) = fun z => curve r w (A ∩ B) z + s*g z + t*j z := by
    funext x
    have hs₁ : curve r w ((A ∪ B) \ A) x = curve r w (A ∪ B) x - curve r w A x :=
      setIntegral_sdiff hA (curve_integrable hr hD hfd (hw.union hw') x) subset_union_left
    have hs₂ : curve r w (B \ (A ∩ B)) x = curve r w B x - curve r w (A ∩ B) x :=
      setIntegral_sdiff hC (curve_integrable hr hB hf' hw' x) inter_subset_right
    rw [show (A ∪ B) \ A = B \ (A ∩ B) by ext; simp] at hs₁
    linarith only [hs₁,hs₂,h₃ x,h₆ x]
  have hsa : Valid (volume.real A) (delta A) := JointEntropy.Comp.delta_valid hA hf
  have htb : Valid (volume.real B) (delta B) := JointEntropy.Comp.delta_valid hB hf'
  have hdu := JointEntropy.Comp.delta_valid hD hfd
  rw [h₁,h₂] at hsa
  rw [h₄,h₅] at htb
  rw [h₇] at hdu
  unfold total
  rw [h₁, h₂, funext h₃, h₄, h₅, funext h₆, h₇, h₉]
  exact block_ineq (curve_profile hr hC hfc (hw.mono_set inter_subset_left)) hg hj
    (JointEntropy.Comp.delta_valid hC hfc) ha hb hs ht hsa htb hdu h₈

end JointEntropy.Ten.Comp
