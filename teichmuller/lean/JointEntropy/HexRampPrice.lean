import JointEntropy.HexRampDefs
import JointEntropy.HexLoss
import JointEntropy.HexRampPenalty

/-! Moving denominator in the lateral quote. The penalty is frozen only
in the upper tangent. Growth of the denominator is charged at unit slope. -/
open Set Filter
open scoped Topology Classical
namespace JointEntropy.Grid.Six.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  new_price slope_price price_jet band_sum band_jet starts_sum plane_jet net_jet
  penalty penalty_bounds penalty_nonneg penalty_mono entry

variable {m : ℕ} {t a : ℝ} {i : Fin m} {A : Set (Fin m)}

private theorem price_freeze {V δ δ' x y : ℝ}
    (hV : 0 < V) (hδ : δ ≤ δ') (hx : 0 < x) (hxy : x ≤ y) :
    Hex.price (Real.log V - δ'/V - Real.log y) ≤
      Hex.price (Real.log V - δ/V - Real.log x) - (Real.log y - Real.log x) := by
  have hm := sub_le_sub_left (div_le_div_of_nonneg_right hδ hV.le) (Real.log V)
  have hd := sub_le_sub hm (Real.log_le_log hx hxy)
  unfold Hex.price
  linarith only [hm, positivePrice_mono (by norm_num : (1:ℝ) ≤ 2.0472) hd,
    sixNegative_mono (neg_le_neg hd)]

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

private theorem price_comp {V δ : ℝ → ℝ} {v L : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hne : a ≠ t)
    (hV : 0 < V t) (hVm : Monotone V) (hδm : Monotone δ)
    (hd : HasDerivAt V v t) (hv : 0 ≤ v)
    (hj : Jet (fun s => Hex.price (Real.log s - δ t/s - Real.log (min a t))) (V t) L) :
    Jet (fun s => Hex.price (Real.log (V s) - δ s / V s - Real.log (min a s)))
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
  exact (price_freeze (hV.trans_le (hVm hs')) (hδm hs') (lt_min ha ht)
    (min_le_min le_rfl hs')).trans (sub_le_sub hG' le_rfl)

private theorem price_ratio {V δ : ℝ} (ht : 0 < t) (hV : 0 < V)
    (hδ : 0 ≤ δ ∧ δ ≤ Real.log 2 * V ∧ δ ≤ 0.157*(t-V)) :
    δ/V ∈ Icc 0 (min (Real.log 2) (0.157*(1-V/t)/(V/t))) := by
  refine ⟨div_nonneg hδ.1 hV.le, le_min ((div_le_iff₀ hV).mpr hδ.2.1) ?_⟩
  rw [show 0.157*(1-V/t)/(V/t) = 0.157*(t-V)/V by field_simp]
  exact div_le_div_of_nonneg_right hδ.2.2 hV.le

/-- The clipped length has velocity one on an occupied segment and zero
on an absent one. The incoming height r is only used in the first case;
the moving denominator of the old cell contributes in both cases. -/
theorem price_jet {r : ℝ} (hr : Hex.Reserve) (h : t ∈ segment i) (hl : 0 < len A t)
    (ha : 0 < a) (hne : a ≠ t) (hr' : r ∈ Ioc (0:ℝ) t) :
    Jet (price A a) t ((if i ∈ A then
      (1 + penalty A t / len A t + (len A t/t - 1 - Real.log (len A t/t)) +
        Hex.rebate (len A t/t) (-Real.log (len A t/t) + penalty A t / len A t)
          (Real.log t - Real.log r)) / len A t +
        (1/min (min a t) r - 1/t) else 0) - (if t < a then 1/t else 0)) := by
  have ht := (segment_sub i h).1
  have hV : len A t ∈ Ioc (0:ℝ) t := ⟨hl, (len_bounds A ht.le).2⟩
  have hmin : min a t ∈ Ioc (0:ℝ) t := ⟨lt_min ha ht, min_le_right _ _⟩
  have hs := Hex.slope_price hr hV (price_ratio ht hl (penalty_bounds A ht.le)) hmin hr'
  have hj := price_comp ht ha hne hl (len_mono A) (penalty_mono A) (len_deriv h A)
    (by split <;> norm_num) hs
  by_cases hi : i ∈ A <;> simp only [hi, ite_true, ite_false, mul_one, mul_zero] at hj ⊢ <;> exact hj

end JointEntropy.Grid.Six.Ramp
