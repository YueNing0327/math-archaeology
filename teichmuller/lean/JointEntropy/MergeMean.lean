import JointEntropy.MergeMeanBase

/-! Face-mean identity for one merged row. Integrating the derivative of
t times the root contributes one copy of the i-th marginal. The other
copy is the i-th term of the original Euler sum. -/

open MeasureTheory Set
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ}

theorem rootCost_euler {c : Pt d} (p : ℝ) (hc : 0 ≤ c) (x : Pt d) :
    rootCost p c 1 x = disc p (powerSum p c x) + ∑ j, qPart p c x j := by
  have h : 0 < 1+powerSum p c x :=
    add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p hc x)
  simp only [rootCost, qPart, ← Finset.sum_mul, Real.one_rpow]
  change (1+powerSum p c x)^(1/p) = disc p (powerSum p c x) +
      powerSum p c x * disc p (powerSum p c x)
  rw [← one_add_mul, disc, gamma, neg_sub, Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']

theorem rootMean_euler {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c) :
    (∫ u in unit d, rootCost p c 1 u) = gMean p c + ∑ j, qMean p c j := by
  have hq (j : Fin d) (_ : j ∈ Finset.univ) := qPart_integrable hp hc j
  simp_rw [rootCost_euler p hc]
  rw [integral_add (unit_integrable (disc_power_continuous hp hc)) (integrable_finsetSum _ hq),
    integral_finsetSum _ hq]
  rfl

variable {c : Pt (d+1)}

private theorem merge_deriv (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) (u : Pt d)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s * rootCost p c 1 (i.insertNth s u))
      (rootCost p c 1 (i.insertNth t u) + qPart p c (i.insertNth t u) i) t := by
  have hp0 := zero_lt_one.trans hp
  have hbase : HasDerivAt (fun s : ℝ => powerSum p c (i.insertNth s u))
      (c i*(p*t^(p-1))) t := by
    simp_rw [powerSum_insert]
    have hd : HasDerivAt (fun s : ℝ => |s|^p) (p*t^(p-1)) t := by
      apply (Real.hasDerivAt_rpow_const (Or.inr hp.le)).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds ht] with x hx
      rw [abs_of_pos hx]
    exact (hd.const_mul _).add_const _
  have hpos := add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p hc (i.insertNth t u))
  have hd := (hasDerivAt_id' t).fun_mul
    ((hbase.const_add 1).rpow_const (p := 1/p) (Or.inl hpos.ne'))
  simp only [rootCost, Real.one_rpow]
  convert hd using 1
  rw [qPart, disc, gamma, neg_sub, Fin.insertNth_apply_same, abs_of_pos ht,
    Real.rpow_sub_one ht.ne']
  field_simp

/-- The tangential coordinate is integrated on the open unit interval.
Differentiation at t = 0 is unnecessary. -/
theorem merge_line (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) (u : Pt d) :
    (∫ t in Ioo (0:ℝ) 1, rootCost p c 1 (i.insertNth t u) + qPart p c (i.insertNth t u) i) =
      boost p c i * rootCost p (merged c i) 1 u := by
  have hline : Continuous (fun t : ℝ => (i.insertNth t u : Pt (d+1))) :=
    continuous_iff_continuousAt.mpr fun t => (Teichmuller.hasDerivAt_insert i u t).continuousAt
  have hr := (rootCost_continuous hp c 1).comp hline
  have hw := ((rootCost_continuous hp c 1).add (qPart_continuous hp hc i)).comp hline
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_id'.mul hr).continuousOn (fun t ht => merge_deriv hp hc i u ht.1)
    (hw.intervalIntegrable _ _)]
  simp only [Pi.mul_apply, Function.comp_apply, one_mul, zero_mul, sub_zero]
  exact rootCost_merged p hc i u

theorem merge_rootMean (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) :
    boost p c i * (∫ u in unit d, rootCost p (merged c i) 1 u) =
      (∫ x in unit (d+1), rootCost p c 1 x) + qMean p c i := by
  have hr := rootCost_continuous hp c 1
  have hq := qPart_continuous hp hc i
  have hs : Continuous (fun x => rootCost p c 1 x + qPart p c x i) := hr.add hq
  rw [qMean, ← integral_add (unit_integrable hr) (unit_integrable hq),
    unit_split hs i, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun u => (merge_line hp hc i u).symm)

theorem merge_mean (hp : 1 < p) (hc : 0 ≤ c) (i : Fin (d+1)) :
    let b := merged c i
    let L := boost p c i
    L*gMean p b-gMean p c =
      2*qMean p c i + ∑ j, (qMean p c (i.succAbove j) - L*qMean p b j) := by
  have h := merge_rootMean hp hc i
  rw [rootMean_euler hp (merged_nonneg hc i), rootMean_euler hp hc,
    Fin.sum_univ_succAbove (qMean p c) i] at h
  dsimp only
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith only [h]

end JointEntropy.Grid
