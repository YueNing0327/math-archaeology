import JointEntropy.DecRampDefs
import JointEntropy.TenRampSlope

/-! Moving denominator in the lateral quote. The penalty is frozen only
in the upper tangent. Growth of the denominator is charged at unit slope. -/
open Set Filter
open scoped Topology Classical
namespace JointEntropy.Grid.Dec.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  new_price slope_price price_jet band_sum band_jet starts_sum plane_jet net_jet

variable {m : ℕ} {r t a : ℝ} {i : Fin m} {A : Set (Fin m)}

private theorem price_freeze (hr : Ten.admissible r) {V δ δ' x y : ℝ}
    (hV : 0 < V) (hδ : δ ≤ δ') (hx : 0 < x) (hxy : x ≤ y) :
    Ten.price r (Real.log V - δ'/V - Real.log y) ≤
      Ten.price r (Real.log V - δ/V - Real.log x) - (Real.log y - Real.log x) := by
  have hm := sub_le_sub_left (div_le_div_of_nonneg_right hδ hV.le) (Real.log V)
  refine (Ten.price_mono hr (sub_le_sub hm (le_refl (Real.log y)))).trans ?_
  have hd := sub_le_sub_left (Real.log_le_log hx hxy) (Real.log V - δ/V)
  unfold Ten.price
  linarith only [positivePrice_mono (by norm_num : (1:ℝ) ≤ 1.431) hd,
    Ten.B_mono hr (neg_le_neg hd)]

private theorem price_log_deriv (ht : 0 < t) (hne : a ≠ t) :
    HasDerivAt (fun s => Real.log (min a s)) (if t < a then 1/t else 0) t := by
  rcases lt_or_gt_of_ne hne with ha | ha
  · rw [ite_eq_right ha.not_gt]
    refine (hasDerivAt_const t (Real.log a)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ha] with s hs
    exact congrArg Real.log (min_eq_left hs.le)
  · rw [ite_eq_left ha, one_div]
    refine (Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ha] with s hs
    exact congrArg Real.log (min_eq_right hs.le)

private theorem price_comp {V δ : ℝ → ℝ} {v L : ℝ} (hr : Ten.admissible r)
    (ht : 0 < t) (ha : 0 < a) (hne : a ≠ t)
    (hV : 0 < V t) (hVm : Monotone V) (hδm : Monotone δ)
    (hd : HasDerivAt V v t) (hv : 0 ≤ v)
    (hj : Jet (fun s => Ten.price r (Real.log s - δ t/s - Real.log (min a t))) (V t) L) :
    Jet (fun s => Ten.price r (Real.log (V s) - δ s / V s - Real.log (min a s)))
      t (L*v - (if t < a then 1/t else 0)) := by
  obtain ⟨G,w,hG,hw,he,hu⟩ := hj
  have hmap : MapsTo V (Ici t) (Ici (V t)) := fun _ h => hVm h
  have hd' := hG.comp t hd.hasDerivWithinAt hmap
  have hdL := ((price_log_deriv ht hne).sub_const (Real.log (min a t))).hasDerivWithinAt
    (s := Ici t)
  refine ⟨_, _, hd'.sub hdL, sub_le_sub (mul_le_mul_of_nonneg_right hw hv) le_rfl, ?_, ?_⟩
  · simp only [Pi.sub_apply, Function.comp_apply, sub_self, sub_zero, he]
  have htend := hd.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmap
  filter_upwards [self_mem_nhdsWithin, htend.eventually hu] with s hs hG'
  have hs' : t ≤ s := hs
  exact (price_freeze hr (hV.trans_le (hVm hs')) (hδm hs') (lt_min ha ht)
    (min_le_min le_rfl hs')).trans (sub_le_sub hG' le_rfl)

private theorem price_ratio {V δ : ℝ} (ht : 0 < t) (hV : 0 < V)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.log 2 * V ∧ δ ≤ 0.173*(t-V)) :
    δ/V ∈ Icc 0 (min (Real.log 2) (0.173*(1-V/t)/(V/t))) := by
  refine ⟨div_nonneg hδ.1 hV.le, le_min ((div_le_iff₀ hV).mpr hδ.2.1) ?_⟩
  rw [show 0.173*(1-V/t)/(V/t) = 0.173*(t-V)/V by field_simp]
  exact div_le_div_of_nonneg_right hδ.2.2 hV.le

/-- The clipped length has velocity one on an occupied segment and zero
on an absent one. The denominator contributes in both cases. -/
theorem price_jet (hr : Ten.admissible r) (h : t ∈ segment i) (hl : 0 < len A t)
    (ha : 0 < a) (hne : a ≠ t) :
    Jet (price r A a) t ((if i ∈ A then
      (1 + penalty A t / len A t + (len A t/t - 1 - Real.log (len A t/t))) / len A t +
        (1/min a t - 1/t) else 0) - (if t < a then 1/t else 0)) := by
  have ht := (segment_sub i h).1
  have hV : len A t ∈ Ioc (0:ℝ) t := ⟨hl, (len_bounds A ht.le).2⟩
  have hmin : min a t ∈ Ioc (0:ℝ) t := ⟨lt_min ha ht, min_le_right _ _⟩
  have hs := Ten.Ramp.slope_price hr hV (price_ratio ht hl (penalty_bounds A ht.le)) hmin
  have hj := price_comp hr ht ha hne hl (len_mono A) (penalty_mono A) (len_deriv h A)
    (by split <;> norm_num) hs
  by_cases hi : i ∈ A <;> simp only [hi, ite_true, ite_false, mul_one, mul_zero] at hj ⊢ <;> exact hj

end JointEntropy.Grid.Dec.Ramp
