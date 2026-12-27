import JointEntropy.DecRampDefs

/-! Continuity of the finite band invoice on the growing physical cube.
At a vanishing width or clipped height the unweighted logarithm is not
continuous. Both weights are kept in the estimate below. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace JointEntropy.Grid.Dec.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  weighted_price_abs weighted_price_continuous weighted_band_continuous plane_continuous
  prices_cap plane_cap demand_continuous demand_zero base_claim

theorem weighted_price_abs {r a b w v p : ℝ} (hr : Ten.admissible r) (hw : w ∈ Icc (0:ℝ) a)
    (hv : v ∈ Icc (0:ℝ) b) (hp : 0 ≤ p) :
    |v*(w*Ten.price r (Real.log a - p/a - Real.log b))| ≤
      a*b + 3*(b*|a*Real.log a| + b*p + a*|b*Real.log b|) := by
  have ha := hw.1.trans hw.2
  have hb := hv.1.trans hv.2
  have hp' : a * |p/a| ≤ p := by
    rcases ha.eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact hp
    rw [abs_of_nonneg (div_nonneg hp ha), mul_div_cancel₀ _ h.ne']
  have ht := (abs_sub (Real.log a - p/a) (Real.log b)).trans
    (add_le_add (abs_sub (Real.log a) (p/a)) le_rfl)
  have hprice := (Ten.abs_price_le hr _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by norm_num)))
  rw [abs_mul, abs_of_nonneg hv.1, abs_mul, abs_of_nonneg hw.1, ← mul_assoc,
    abs_mul a, abs_of_nonneg ha, abs_mul b, abs_of_nonneg hb]
  refine (mul_le_mul (mul_le_mul hv.2 hw.2 hw.1 hb) hprice (abs_nonneg _)
    (mul_nonneg hb ha)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hp' hb]


variable {m : ℕ} {r h : ℝ} {f : Fin m → ℝ}

/-- At either zero face a continuous upper bound for the *absolute*
price tends to zero, using continuity of x log x also at x = 0. -/
theorem weighted_price_continuous {a b w v p : ℝ → ℝ}
    (hr : Ten.admissible r) (ha : Continuous a) (hb : Continuous b) (hw : Continuous w)
    (hv : Continuous v) (hp : Continuous p)
    (hwa : ∀ t ∈ Icc (0:ℝ) 1, w t ∈ Icc (0:ℝ) (a t))
    (hvb : ∀ t ∈ Icc (0:ℝ) 1, v t ∈ Icc (0:ℝ) (b t))
    (hpa : ∀ t ∈ Icc (0:ℝ) 1, p t ∈ Icc (0:ℝ) (Real.log 2 * a t)) :
    ContinuousOn (fun t => v t * (w t * Ten.price r
      (Real.log (a t) - p t / a t - Real.log (b t)))) (Icc (0:ℝ) 1) := by
  let F := fun t => v t * (w t * Ten.price r
    (Real.log (a t) - p t / a t - Real.log (b t)))
  let B := fun t => a t * b t + 3 *
    (b t * |a t * Real.log (a t)| + b t * p t + a t * |b t * Real.log (b t)|)
  have hB : Continuous B :=
    (ha.mul hb).add (continuous_const.mul (((hb.mul (Real.continuous_mul_log.comp ha).abs).add
      (hb.mul hp)).add (ha.mul (Real.continuous_mul_log.comp hb).abs)))
  have hFB (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : -B s ≤ F s ∧ F s ≤ B s :=
    abs_le.mp (weighted_price_abs hr (hwa s hs) (hvb s hs) (hpa s hs).1)
  intro t ht
  by_cases hz : a t = 0 ∨ b t = 0
  · have h0 : B t = 0 := by
      rcases hz with he|he
      · have hep := hpa t ht
        rw [he, mul_zero] at hep
        simp [B, he, le_antisymm hep.2 hep.1]
      · simp [B, he]
    have hF0 : F t = 0 := by
      have h := hFB t ht
      rw [h0, neg_zero] at h
      exact le_antisymm h.2 h.1
    have hlim : Tendsto B (𝓝[Icc (0:ℝ) 1] t) (𝓝 0) := by
      rw [← h0]
      exact hB.continuousWithinAt
    have hlim' := hlim.neg
    rw [neg_zero] at hlim'
    change Tendsto F _ (𝓝 (F t))
    rw [hF0]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim' hlim
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (hFB s hs).1)
      (by filter_upwards [self_mem_nhdsWithin] with s hs using (hFB s hs).2)
  · obtain ⟨h₁, h₂⟩ := not_or.mp hz
    have hx := ((ha.continuousAt.log h₁).sub (hp.continuousAt.div ha.continuousAt h₁)).sub
      (hb.continuousAt.log h₂)
    exact (hv.continuousAt.mul
      (hw.continuousAt.mul ((Ten.price_continuous hr).continuousAt.comp hx))).continuousWithinAt

/-- Every horizontal band, including an empty one, has continuous
clipped contribution. This does not assert continuity of band alone. -/
theorem weighted_band_continuous (hr : Ten.admissible r) (hf : ∀ i, 0 ≤ f i)
    (hh : h ∈ marks f) :
    ContinuousOn (fun t => thick f h t * band r f h t) (Icc (0:ℝ) 1) := by
  simp only [band, Finset.mul_sum]
  apply continuousOn_finsetSum
  intro i _
  by_cases hi : i ∈ stack f h
  · simp only [indicator_of_mem hi]
    have hth : Continuous (thick f h) :=
      (continuous_const.min continuous_id').sub (continuous_const.min continuous_id')
    refine weighted_price_continuous hr (len_continuous (stack f h))
      (continuous_const.min continuous_id') (width_continuous i) hth
      (penalty_continuous (stack f h)) (fun t _ => ⟨width_nonneg i t, width_le_len hi t⟩) ?_
      (fun t _ => ⟨penalty_nonneg _ _, penalty_le_len _ _⟩)
    intro t ht
    obtain ⟨h₀, h₁⟩ := thick_bounds hf hh ht.1
    exact ⟨h₀, h₁.trans (min_le_min hi le_rfl)⟩
  · simp only [indicator_of_notMem hi, mul_zero]
    exact continuousOn_const

theorem plane_continuous (hr : Ten.admissible r) (hf : ∀ i, 0 ≤ f i) :
    ContinuousOn (plane r f) (Icc (0:ℝ) 1) := by
  unfold plane
  exact continuousOn_finsetSum _ (fun _ hh => weighted_band_continuous hr hf hh)

end JointEntropy.Grid.Dec.Ramp

