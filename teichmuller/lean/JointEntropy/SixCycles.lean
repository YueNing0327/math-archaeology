import JointEntropy.Cycles

/-! six-normal.md §1: keep the nonlinear return charge. Its conjugate
is computed over nonnegative steps, with the maximum at zero for a ≤ 1. -/
noncomputable section
namespace JointEntropy

def returnDual (a : ℝ) : ℝ :=
  if a ≤ 1 then 0 else (1+a)*Real.log ((1+a)/2) - (a-1)

theorem returnDual_bound {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    a*s - returnDual a ≤ returnGain s := by
  unfold returnDual returnGain
  split
  · rename_i h
    linarith only [Real.add_one_le_exp s, mul_le_mul_of_nonneg_right h hs]
  · have hp : 0 < (1+a)/2 := by positivity
    have h := Real.add_one_le_exp (s - Real.log ((1+a)/2))
    rw [Real.exp_sub, Real.exp_log hp, le_div_iff₀ hp] at h
    linarith only [h]

theorem returnDual_attained {a : ℝ} (ha : 0 ≤ a) :
    ∃ s : ℝ, 0 ≤ s ∧ returnDual a = a*s - returnGain s := by
  by_cases h : a ≤ 1
  · exact ⟨0, le_rfl, by simp [returnDual, returnGain, h]⟩
  · have hp : 0 < (1+a)/2 := by positivity
    refine ⟨Real.log ((1+a)/2), Real.log_nonneg (by linarith), ?_⟩
    rw [returnDual, ite_eq_right h, returnGain, Real.exp_log hp]
    ring

theorem returnDual_eq_sSup {a : ℝ} (ha : 0 ≤ a) :
    returnDual a = sSup ((fun s => a*s - returnGain s) '' Set.Ici 0) := by
  apply Eq.symm
  apply IsGreatest.csSup_eq
  obtain ⟨s, hs, he⟩ := returnDual_attained ha
  refine ⟨⟨s, hs, he.symm⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact sub_le_comm.mp (returnDual_bound ha ht)

theorem returnDual_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ returnDual a := by
  simpa [returnGain] using (sub_le_comm.mp (returnDual_bound ha (le_refl (0:ℝ))))

/-- Fenchel bounds for the four ordinary steps and the return step
at one and the same slope, including slopes strictly greater than 1. -/
theorem same_slope_return {F r a X s : ℝ} (hr : 0 < r)
    (ha : a ∈ Set.Icc 0 (F-1)) (hs : 0 ≤ s) :
    a*(X+s) - r*((1+a)*Real.log (1+a)-a) - returnDual a ≤
      r*positivePrice F (X/r) + returnGain s := by
  have h := mul_le_mul_of_nonneg_left (positivePrice_affine_le ha (X/r)) hr.le
  rw [mul_sub, show r*(a*(X/r)) = a*X by field_simp] at h
  linarith only [h, returnDual_bound ha.1 hs]

variable {V : Type*} {B : ℝ → ℝ}

private theorem descent_superadd (hconv : ConvexOn ℝ (Set.Ici 0) B) (h0 : B 0 = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : B x + B y ≤ B (x+y) := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | hp
  · rw [show x = 0 by linarith, h0, zero_add, zero_add]
  have hsum : x/(x+y) + y/(x+y) = 1 := by rw [← add_div, div_self hp.ne']
  have h₁ := hconv.2 (Set.mem_Ici.mpr hp.le) (Set.mem_Ici.mpr le_rfl)
    (div_nonneg hx hp.le) (div_nonneg hy hp.le) hsum
  have h₂ := hconv.2 (Set.mem_Ici.mpr hp.le) (Set.mem_Ici.mpr le_rfl)
    (div_nonneg hy hp.le) (div_nonneg hx hp.le) ((add_comm _ _).trans hsum)
  simp only [smul_eq_mul, mul_zero, add_zero, h0, div_mul_cancel₀ _ hp.ne'] at h₁ h₂
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← add_mul, hsum, one_mul]

private theorem descent_total (hconv : ConvexOn ℝ (Set.Ici 0) B) (h0 : B 0 = 0)
    (U : Finset V) (t : V → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∑ i ∈ U, B (t i) ≤ B (∑ i ∈ U, t i) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [h0]
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans
      (descent_superadd hconv h0 (ht i) (Finset.sum_nonneg fun j _ => ht j))

variable [Fintype V]

/-- six-normal.md §1: combine all descending costs before applying duality.
The two right-hand terms have never been replaced by a single positive price. -/
theorem six_descent_budget (hconv : ConvexOn ℝ (Set.Ici 0) B) (h0 : B 0 = 0)
    (hdual : ∀ t, 0 ≤ t → ∃ a ∈ Set.Icc (0:ℝ) 1.04715,
      B t ≤ a*t - 4*((1+a)*Real.log (1+a)-a) - returnDual a)
    (t : V → ℝ) (X s : ℝ) (ht : ∀ i, 0 ≤ t i) (hX : 0 ≤ X) (hs : 0 ≤ s)
    (hsum : (∑ i, t i) = X+s) :
    ∑ i, B (t i) ≤ 4 * positivePrice 2.0472 (X/4) + returnGain s := by
  have hb := descent_total hconv h0 Finset.univ t ht
  rw [hsum] at hb
  obtain ⟨a, ha, h⟩ := hdual (X+s) (add_nonneg hX hs)
  have ha' : a ∈ Set.Icc 0 ((2.0472:ℝ)-1) := ⟨ha.1, by linarith only [ha.2]⟩
  exact hb.trans (h.trans (same_slope_return (by norm_num) ha' hs))

variable [DecidableEq V]

/-- A cycle through the fixed face uses the full nonlinear return;
a cycle avoiding that face uses s = 0. Disjoint cycles are allowed. -/
theorem six_cycle_price (hconv : ConvexOn ℝ (Set.Ici 0) B)
    (hB₀ : ∀ t, t ≤ 0 → B t = 0)
    (hdual : ∀ t, 0 ≤ t → ∃ a ∈ Set.Icc (0:ℝ) 1.04715,
      B t ≤ a*t - 4*((1+a)*Real.log (1+a)-a) - returnDual a)
    (k : V) (L : V → ℝ) (hk : L k = 1) (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hn : Fintype.card V ≤ 6) (σ : Equiv.Perm V) :
    0 ≤ ∑ i, cyclePrice k L 2.0472 B i (σ i) := by
  refine cycle_price_of_budget k L hk hL (by norm_num) (r := 4) (by norm_num)
    ?_ hB₀ (six_descent_budget hconv (hB₀ 0 le_rfl) hdual) σ
  norm_num
  exact_mod_cast hn

/-- The six-dimensional balance result for any price with the given
one-variable dual certificate. Monotonicity of B is not needed. -/
theorem six_balanced_price (hconv : ConvexOn ℝ (Set.Ici 0) B)
    (hB₀ : ∀ t, t ≤ 0 → B t = 0)
    (hdual : ∀ t, 0 ≤ t → ∃ a ∈ Set.Icc (0:ℝ) 1.04715,
      B t ≤ a*t - 4*((1+a)*Real.log (1+a)-a) - returnDual a)
    (k : V) (L : V → ℝ) (hk : L k = 1) (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hn : Fintype.card V ≤ 6) (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbal : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    0 ≤ ∑ i, ∑ j, w i j * cyclePrice k L 2.0472 B i j :=
  balanced_of_perm w _ hw hbal (fun i => by simp [cyclePrice])
    (six_cycle_price hconv hB₀ hdual k L hk hL hn)

end JointEntropy
