import JointEntropy.QuartDefs
import JointEntropy.GridUpperCharge

/-! Terminal charges on a four-dimensional normal face. We first fold
over the removed coordinate, so each nonempty line contributes one
seat, not one per occupied cell. No connectedness hypothesis is used. -/
open MeasureTheory Set
open scoped Classical
namespace JointEntropy.Grid.Quart

variable {d m : ℕ} {p x : ℝ}

-- The two extreme cuts from ThreePremium, without the later span test.
private theorem endpoints (X : Set (Fin m)) (s : ℝ) :
    minFee (strip X) (1-s) s ≤ tent s (frac X) := by
  have h {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) := minFee_le (strip_measurable X) (strip_sub X) (1-s) s hu
  rw [tent, ← min_sub_sub_right]
  apply le_min
  · have hc := h (right_mem_Icc.mpr zero_le_one)
    rw [sdiff_eq_empty.mpr (strip_sub X), measureReal_sdiff (strip_sub X)
      (strip_measurable X) measure_Ioo_lt_top.ne, Real.volume_real_Ioo_of_le zero_le_one,
      strip_volume, measureReal_empty] at hc
    exact hc.trans_eq (by ring)
  · have hz : minFee (strip X) (1-s) s ≤ (1-s)*frac X := by
      simpa [strip_volume] using h (left_mem_Icc.mpr zero_le_one)
    exact hz.trans_eq (by ring)

private theorem premium_kernel (hp : 1 < p) (X : Set (Fin m)) :
    premium p X ≤ kernel p (frac X) := by
  rw [premium, ← tent_density hp (frac_mem X)]
  refine setIntegral_mono_on
    (minFee_density_integrable hp (strip_measurable X) (strip_sub X))
    (tent_density_integrable hp _) measurableSet_Ioo fun s hs => ?_
  exact mul_le_mul_of_nonneg_right (endpoints X s)
    (tentDensity_nonneg hp (Ioo_subset_Icc_self hs))

private theorem kernel_bound (hp : 1 < p) (hx : x ∈ Icc (0:ℝ) 1) :
    kernel p x ≤ x*D₁ x := by
  rcases hx.1.eq_or_lt with hz|hx0
  · rw [← hz]
    simp [kernel]
  have hp0 := zero_lt_one.trans hp
  have hg : 0 ≤ 1-1/p := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  have hr := sub_nonneg.mpr hx.2
  have hc : kernel p x ≤ 1-x :=
    (mul_le_of_le_one_right (mul_nonneg hg hr)
      (sub_le_self _ (Real.rpow_nonneg hr _))).trans
      (mul_le_of_le_one_left hr (sub_le_self _ (by positivity)))
  rw [D₁, mul_sub, mul_div_cancel₀ _ hx0.ne']
  linarith only [hc,hx.2]

private theorem D₂_bound (hx : x ∈ Icc (0:ℝ) 1) : x*D₂ x ≤ x*D₁ x := by
  rcases hx.1.eq_or_lt with hz|hx0
  · rw [← hz, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ hx0.le
  unfold D₂ D₁
  split
  · have h := sq_nonneg (Real.sqrt (2/x)-1)
    have hs := Real.sq_sqrt (by positivity : 0 ≤ 2/x)
    linarith only [h,hs]
  · field_simp
    linarith only [hx.2]

variable [NeZero m]

theorem charge_slices (f : Set (Fin m) → ℝ)
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    charge f i A / m = ∑ y, f (slices A i y) := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have he (y : Cell d m) (j : Fin m) : line A i (i.insertNth j y) = slices A i y := by
    ext t
    simp [line,slices]
  rw [charge, ← e.sum_comp (fun y => f (line A i y)), Fintype.sum_prod_type,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  change (∑ j, f (line A i (i.insertNth j y))) / m = _
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hm]

theorem pi₀_slices (f : ℝ → ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    pi₀ f A i = ∑ y, frac (slices A i y) * f (frac (slices A i y)) := by
  rw [pi₀, weightSum, sum_line_density A i (fun E => f (frac E))]
  exact charge_slices (fun E => frac E*f (frac E)) A i

theorem V_slices (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    V A = ∑ y, frac (slices A i y) := by
  change pi₀ (fun _ => 1) A i = _
  rw [pi₀_slices]
  simp only [mul_one]

theorem terminal {d m : ℕ} [NeZero m] {p : ℝ} (hp : 1 < p)
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    2*seats (foot A i) = 2*V A+pi₁ A i ∧ N p A i ≤ pi₁ A i ∧ pi₂ A i ≤ pi₁ A i := by
  rw [V_slices A i, pi₁, pi₂, pi₀_slices, pi₀_slices, N, charge_slices]
  refine ⟨?_, ?_, ?_⟩
  · rw [seats, weightSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hmem : y ∈ foot A i ↔ 0 < frac (slices A i y) := by
      simp only [foot, rowLength, tracks, strip_volume, mem_ofPred_eq]
    rcases (frac_mem (slices A i y)).1.eq_or_lt with h|h
    · rw [indicator_of_notMem (mt hmem.mp h.not_lt), ← h]
      ring
    · rw [indicator_of_mem (hmem.mpr h), D₁, mul_sub, mul_div_cancel₀ _ h.ne']
      ring
  · exact Finset.sum_le_sum fun y _ =>
      (premium_kernel hp (slices A i y)).trans (kernel_bound hp (frac_mem _))
  · exact Finset.sum_le_sum fun _ _ => D₂_bound (frac_mem _)

end JointEntropy.Grid.Quart
