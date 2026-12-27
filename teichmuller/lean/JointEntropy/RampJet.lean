import JointEntropy.RampDefs

/-! Right-hand upper tangents for the clipped cube. Each operation
retains an actual local majorant and equality at the contact point. -/
namespace JointEntropy.Grid.Ramp
open Set Filter
open scoped Topology

variable {F G : ℝ → ℝ} {t a b c v : ℝ}

theorem jet_of_derivWithin (h : HasDerivWithinAt F v (Ici t) t) : Jet F t v :=
  ⟨F, v, h, le_rfl, rfl, .of_forall fun _ => le_rfl⟩

theorem jet_of_deriv (h : HasDerivAt F v t) : Jet F t v :=
  jet_of_derivWithin h.hasDerivWithinAt

theorem Jet.mono (h : Jet F t b) (hbc : b ≤ c) : Jet F t c := by
  obtain ⟨H, w, hd, hw, he, hu⟩ := h
  exact ⟨H, w, hd, hw.trans hbc, he, hu⟩

theorem Jet.congr (h : Jet F t b) (heq : F =ᶠ[𝓝[≥] t] G) : Jet G t b := by
  obtain ⟨H, w, hd, hw, he, hu⟩ := h
  refine ⟨H, w, hd, hw, he.trans (heq.eq_of_nhdsWithin (mem_Ici.mpr le_rfl)), ?_⟩
  filter_upwards [heq, hu] with x hx hux
  exact hx.symm.le.trans hux

theorem Jet.add (h : Jet F t b) (h' : Jet G t c) :
    Jet (fun x => F x + G x) t (b+c) := by
  obtain ⟨H, w, hd, hw, he, hu⟩ := h
  obtain ⟨K, z, hd', hz, he', hu'⟩ := h'
  refine ⟨H + K, w+z, hd.add hd', add_le_add hw hz, ?_, ?_⟩
  · exact congrArg₂ (· + ·) he he'
  · filter_upwards [hu, hu'] with x hx hx'
    exact add_le_add hx hx'

/-- Because the left factor is nonnegative throughout a right neighbourhood,
multiplying the majorant preserves the local order as well as the slope bound. -/
theorem Jet.mul_left_within (h : Jet F t b) (hd : HasDerivWithinAt G c (Ici t) t)
    (hn : ∀ᶠ s in 𝓝[≥] t, 0 ≤ G s) :
    Jet (fun x => G x * F x) t (c * F t + G t * b) := by
  obtain ⟨H, w, hd', hw, he, hu⟩ := h
  refine ⟨G * H, _, hd.mul hd', ?_, ?_, ?_⟩
  · rw [he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw (hn.self_of_nhdsWithin (mem_Ici.mpr le_rfl)))
  · exact congrArg (G t * ·) he
  · filter_upwards [hn, hu] with x hx hux
    exact mul_le_mul_of_nonneg_left hux hx

theorem Jet.mul_left (h : Jet F t b) (hd : HasDerivAt G c t)
    (hn : ∀ᶠ s in 𝓝[≥] t, 0 ≤ G s) :
    Jet (fun x => G x * F x) t (c * F t + G t * b) :=
  h.mul_left_within hd.hasDerivWithinAt hn

theorem Jet.const_mul (h : Jet F t b) (ha : 0 ≤ a) : Jet (fun x => a * F x) t (a*b) := by
  simpa only [zero_mul, zero_add] using
    h.mul_left (hasDerivAt_const t a) (.of_forall fun _ => ha)

theorem jet_sum {ι : Type*} {F : ι → ℝ → ℝ} {b : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, Jet (F i) t (b i)) :
    Jet (fun x => ∑ i ∈ s, F i x) t (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact jet_of_deriv (hasDerivAt_const t 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end JointEntropy.Grid.Ramp
