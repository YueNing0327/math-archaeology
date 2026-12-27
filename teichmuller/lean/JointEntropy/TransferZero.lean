import JointEntropy.TransferDefs
import JointEntropy.TransferZoom

/-! Pure bottom projection by a uniform perturbation estimate. An added
self-coordinate a changes each marginal and the cost at each grid cell
by at most a. No differentiability at the zero power vector is needed. -/
open MeasureTheory Set Filter
open scoped Topology
namespace JointEntropy.Grid
variable {d m : ℕ} {p a : ℝ} {c : Pt d}

private theorem zero_coeff_power (p a : ℝ) (hc : 0 ≤ c)
    (u : Pt d) (k : Fin d) :
    coeff p c u k * powerSum p (zoom p c a) u = zoom p c a k * |u k|^p := by
  have h (j : Fin d) (_ : j ∈ Finset.univ) : 0 ≤ c j * |u j|^p :=
    mul_nonneg (hc j) (Real.rpow_nonneg (abs_nonneg _) _)
  have hmul : coeff p c u k * powerSum p c u = c k * |u k|^p := by
    by_cases hz : powerSum p c u = 0
    · rw [hz, mul_zero]
      exact le_antisymm (h k (Finset.mem_univ k))
        ((Finset.single_le_sum h (Finset.mem_univ k)).trans_eq hz)
    · exact div_mul_cancel₀ _ hz
  rw [powerSum_zoom, ← mul_div_assoc, hmul, zoom, div_mul_eq_mul_div]

/-- The pointwise marginal comparison is uniform, including at zero. -/
private theorem zero_point_le (hp : 1 < p) (hc : 0 ≤ c) (ha : 0 < a)
    (u : Pt d) (k : Fin d) :
    coeff p c u k * (powerSum p c u)^(1/p) ≤ a + a * qPart p (zoom p c a) u k := by
  have hp0 := zero_lt_one.trans hp
  let Z := powerSum p (zoom p c a) u
  have hZ : 0 ≤ Z := powerSum_nonneg p (zoom_nonneg p hc ha) u
  have hdisc : disc p Z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right hZ) (neg_nonpos.mpr (gamma_pos hp).le)
  have hroot : (powerSum p c u)^(1/p) ≤ a * ((1+Z) * disc p Z) := by
    calc
      _ ≤ rootCost p c (a*1) u := Real.rpow_le_rpow (powerSum_nonneg p hc u)
        (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) p)) (by positivity)
      _ = a * rootCost p (zoom p c a) 1 u := (rootCost_scale hp hc ha zero_le_one u).symm
      _ = _ := by
        change a * ((1:ℝ)^p + Z)^(1/p) = _
        rw [Real.one_rpow, disc, gamma, neg_sub, Real.rpow_sub_one
          (by positivity : 1+Z ≠ 0), mul_div_cancel₀ _ (by positivity : 1+Z ≠ 0)]
  obtain ⟨hπ, hπ'⟩ := coeff_bounds p hc u k
  have hfirst : coeff p c u k * disc p Z ≤ 1 :=
    (mul_le_of_le_one_right hπ hdisc).trans hπ'
  rw [qPart, ← zero_coeff_power p a hc u k]
  change _ ≤ a + a * (coeff p c u k * Z * disc p Z)
  linarith only [mul_le_mul_of_nonneg_left hroot hπ, mul_le_mul_of_nonneg_left hfirst ha.le]

theorem zeroMarginal_le (hp : 1 < p) (hc : 0 ≤ c) (ha : 0 < a) (k : Fin d) :
    zeroMarginal p c k ≤ a + a * qMean p (zoom p c a) k := by
  have hm : Measurable (powerSum p c) := by
    unfold powerSum
    exact Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.mul ((continuous_apply j).abs.measurable.pow_const p)
  have hq := (qPart_integrable hp (zoom_nonneg p hc ha) k).integrable.const_mul a
  have ht := (unit_integrable (d := d) (continuous_const (y := a))).integrable
  have hi := ht.add hq
  have h₀ : IntegrableOn (fun u => coeff p c u k * (powerSum p c u)^(1/p)) (unit d) :=
    hi.mono_nonneg ((coeff_measurable hp c k).mul
      (hm.pow_const (1/p))).aestronglyMeasurable
      (.of_forall fun u => mul_nonneg (coeff_bounds p hc u k).1
        (Real.rpow_nonneg (powerSum_nonneg p hc u) _))
      (.of_forall fun u => zero_point_le hp hc ha u k)
  have h := integral_mono h₀ hi (fun u => zero_point_le hp hc ha u k)
  simp only [Pi.add_apply, integral_add ht hq, setIntegral_const, measureReal_def,
    unit_volume, ENNReal.toReal_one, one_smul, integral_const_mul] at h
  exact h

/-- Restricting the nonnegative height tail to t>a can only decrease it. -/
private theorem avg_bottom_le (hp : 1 < p) (hc : 0 ≤ c) (ha : 0 < a) (x : Cell d m) :
    avg x (rootCost p c a) ≤ a + avg x (rootCost p c 0) := by
  obtain ⟨hi, he⟩ := avg_layer_tail hp hc x (le_refl (0:ℝ))
  have hg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => avg x (layerLoss p c t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integral_nonneg fun u => shade_nonneg hp (powerSum_nonneg p hc (point x u))
      (one_div_nonneg.mpr (mem_Ioi.mp ht).le)
  have h := setIntegral_mono_set (s := Ioi a) hi hg
    (.of_forall (fun _ h => Ioi_subset_Ioi ha.le h))
  rw [(avg_layer_tail hp hc x ha.le).2, he] at h
  linarith only [h]

private theorem graph_bottom_le (hp : 1 < p) (hc : 0 ≤ c) (ha : 0 < a)
    (E : Set (Cell d m)) :
    a * graphPay p (zoom p c a) E (fun _ => 1) ≤
      E.ncard * a + graphPay p c E (fun _ => 0) := by
  rw [graphPay_scale hp hc ha E _ (fun _ => zero_le_one), graphPay, graphPay,
    weightSum_eq, weightSum_eq]
  simp only [mul_one]
  have h := Finset.sum_le_sum (s := E.toFinite.toFinset) (fun x _ => avg_bottom_le hp hc ha x)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
  simpa only [Set.Finite.toFinset_eq_toFinset, ← Set.ncard_eq_toFinset_card] using h

/-- Pure projection with zero self coefficient. The finite sums are
taken over the original cell set and the original coordinate lines. -/
theorem zero_projection [NeZero m] (hp : 1 < p) (hc : 0 ≤ c) (E : Set (Cell d m)) :
    ∑ k, zeroMarginal p c k * projMass E k ≤ graphPay p c E (fun _ => 0) := by
  let B := graphPay p c E (fun _ => 0)
  let M := (∑ k, projMass E k) + E.ncard
  have ht : Tendsto (fun a : ℝ => a * M + B) (𝓝[>] 0) (𝓝 B) := by
    have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul, zero_add] using (hi.mul_const M).add_const B
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' := mem_Ioi.mp ha
  have hpos : 0 ≤ gMean p (zoom p c a) := integral_nonneg fun u =>
    Real.rpow_nonneg (add_nonneg zero_le_one
      (powerSum_nonneg p (zoom_nonneg p hc ha') u)) _
  have hproj := pure_projection hp (zoom_nonneg p hc ha') E
  have h₁ := (mul_le_mul_of_nonneg_left hproj ha'.le).trans (graph_bottom_le hp hc ha' E)
  have h₂ : 0 ≤ a * (gMean p (zoom p c a) * E.ncard) :=
    mul_nonneg ha'.le (mul_nonneg hpos (by positivity))
  calc
    _ ≤ ∑ k, (a + a * qMean p (zoom p c a) k) * projMass E k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (zeroMarginal_le hp hc ha' k)
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    _ = a * (∑ k, projMass E k) + a * (∑ k, qMean p (zoom p c a) k * projMass E k) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      unfold M B
      linarith only [h₁, h₂]

end JointEntropy.Grid

