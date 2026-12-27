import JointEntropy.KernelCosts

/-! The second projection, paths.md §4. We use the chord for the discount
in total power. The common comparison scale min 1 (b/t) works on both sides
of the height b, including the endpoint where the retained length is zero. -/

open MeasureTheory Set
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ} {c : Pt d}

theorem coeff_bounds (p : ℝ) (hc : 0 ≤ c) (u : Pt d) (k : Fin d) :
    coeff p c u k ∈ Icc 0 1 := by
  have hk (j : Fin d) : 0 ≤ c j * |u j|^p :=
    mul_nonneg (hc j) (Real.rpow_nonneg (abs_nonneg _) _)
  have hs := powerSum_nonneg p hc u
  refine ⟨div_nonneg (hk k) hs, ?_⟩
  unfold coeff
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  · exact (div_le_one h).mpr (Finset.single_le_sum (fun j _ => hk j) (Finset.mem_univ k))

private theorem power_cont (hp : 1 < p) (c : Pt d) : Continuous (powerSum p c) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul
    ((continuous_apply j).abs.rpow_const (fun _ => Or.inr (zero_lt_one.trans hp).le))

theorem coeff_measurable (hp : 1 < p) (c : Pt d) (k : Fin d) :
    Measurable (fun u => coeff p c u k) := by
  have hm : Continuous (fun u : Pt d => c k * |u k|^p) :=
    continuous_const.mul ((continuous_apply k).abs.rpow_const fun _ =>
      Or.inr (zero_lt_one.trans hp).le)
  exact hm.measurable.div (power_cont hp c).measurable

theorem shade_bounds (hp : 1 < p) {Z r : ℝ} (hZ : 0 ≤ Z) (hr : 0 ≤ r) :
    shade p Z r ∈ Icc 0 1 := by
  have hs := mul_nonneg hZ (Real.rpow_nonneg hr p)
  exact ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right hs) (neg_nonpos.mpr (gamma_pos hp).le)),
    sub_le_self _ (Real.rpow_nonneg (add_nonneg zero_le_one hs) _)⟩

theorem tax_integrable (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun u => coeff p c u k * shade p (powerSum p c u) r) (unit d) := by
  have hs : Continuous (fun u => shade p (powerSum p c u) r) := by
    unfold shade disc
    refine continuous_const.sub ((continuous_const.add
      ((power_cont hp c).mul continuous_const)).rpow_const ?_)
    exact fun u => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (powerSum_nonneg p hc u) (Real.rpow_nonneg hr p))).ne'
  have h1 : IntegrableOn (fun _ : Pt d => (1:ℝ)) (unit d) :=
    unit_integrable continuous_const
  refine h1.mono' ((coeff_measurable hp c k).mul hs.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have h1' := coeff_bounds p hc u k
  have h2' := shade_bounds hp (powerSum_nonneg p hc u) hr
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1'.1 h2'.1)]
  exact (mul_le_of_le_one_right h1'.1 h2'.2).trans h1'.2

theorem tax_one (hp : 1 < p) (_hc : 0 ≤ c) (k : Fin d) :
    tax p c k 1 = gamma p * qHat p c k := by
  rw [qHat, mul_div_cancel₀ _ (gamma_pos hp).ne']
  simp only [tax, coeff, shade, Real.one_rpow, mul_one, share, loss]

theorem tax_mono (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) :
    MonotoneOn (tax p c k) (Ici 0) := by
  intro r hr s hs hrs
  refine integral_mono (tax_integrable hp hc k hr) (tax_integrable hp hc k hs) fun u =>
    mul_le_mul_of_nonneg_left ?_ (coeff_bounds p hc u k).1
  have hZ := powerSum_nonneg p hc u
  exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hZ (Real.rpow_nonneg hr p)))
    (add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr hrs (zero_lt_one.trans hp).le) hZ) 1)
    (neg_nonpos.mpr (gamma_pos hp).le)) 1

private theorem shade_scale_lower (hp : 1 < p) {Z z r : ℝ}
    (hZ : 0 ≤ Z) (hz : 0 ≤ z) (hr : r ∈ Icc 0 1) :
    r^p * shade p Z z ≤ shade p Z (r*z) := by
  have hs := mul_nonneg hZ (Real.rpow_nonneg hz p)
  have h := (disc_convex hp).2 (mem_Ici.mpr hs) (mem_Ici.mpr (le_refl (0:ℝ)))
    (Real.rpow_nonneg hr.1 p)
    (sub_nonneg.mpr (Real.rpow_le_one hr.1 hr.2 (zero_lt_one.trans hp).le)) (by ring)
  have h0 : disc p 0 = 1 := by simp [disc]
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at h
  rw [shade, shade, Real.mul_rpow hr.1 hz, mul_left_comm Z]
  linarith only [h]

theorem tax_scale_lower (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) {r z : ℝ}
    (hr : r ∈ Icc 0 1) (hz : 0 ≤ z) :
    r^p * tax p c k z ≤ tax p c k (r*z) := by
  rw [tax, tax, ← integral_const_mul]
  refine integral_mono ((tax_integrable hp hc k hz).const_mul _)
    (tax_integrable hp hc k (mul_nonneg hr.1 hz)) fun u => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (shade_scale_lower hp (powerSum_nonneg p hc u) hz hr)
    (coeff_bounds p hc u k).1

/-- Compared with the uncut layer, the two charges combine to exactly
`tax 1 * (b - a*(a/b)^p)`. This avoids dividing by the discarded length. -/
theorem tax_layer (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d) {a b t : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    baseTax p c k b t - gamma p*qHat p c k*(b-a) -
      qHat p c k*(b*kernel p ((b-a)/b)) ≤ a*tax p c k (a/t) := by
  rcases (ha.trans hab).eq_or_lt with hb | hb
  · have ha0 := le_antisymm (hab.trans hb.ge) ha
    simp [ha0, ← hb, baseTax]
  let r := a/b
  let z := min 1 (b/t)
  have hr : r ∈ Icc 0 1 := ⟨div_nonneg ha hb.le, (div_le_one hb).mpr hab⟩
  have hz : z ∈ Icc 0 1 := ⟨le_min zero_le_one (div_nonneg hb.le ht.le), min_le_left _ _⟩
  have hu : r*z ≤ a/t := by
    refine (mul_le_mul_of_nonneg_left (min_le_right 1 (b/t)) hr.1).trans_eq ?_
    unfold r
    field_simp
  have h1 := (tax_mono hp hc k hz.1 (mem_Ici.mpr zero_le_one) hz.2).trans_eq (tax_one hp hc k)
  have h2 := (tax_scale_lower hp hc k hr hz.1).trans
    (tax_mono hp hc k (mul_nonneg hr.1 hz.1) (div_nonneg ha ht.le) hu)
  have hpay : qHat p c k*(b*kernel p ((b-a)/b)) =
      gamma p*qHat p c k * (a*(1-r^p)) := by
    have hq : 1-(b-a)/b = r := by unfold r; field_simp; ring
    have hbr : b*r = a := mul_div_cancel₀ _ hb.ne'
    rw [kernel, hq]
    change qHat p c k*(b*(gamma p*r*(1-r^p))) = _
    conv => rhs; rw [← hbr]
    ring
  have hcost : 0 ≤ b-a*r^p :=
    sub_nonneg.mpr ((mul_le_of_le_one_right ha
      (Real.rpow_le_one hr.1 hr.2 (zero_lt_one.trans hp).le)).trans hab)
  rw [hpay, baseTax]
  calc
    _ = b*tax p c k z - gamma p*qHat p c k*(b-a*r^p) := by unfold z; ring
    _ ≤ b*tax p c k z - tax p c k z*(b-a*r^p) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right h1 hcost) _
    _ = a*(r^p * tax p c k z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 ha

end JointEntropy.Grid

