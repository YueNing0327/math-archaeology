import JointEntropy.RectThreshold
import JointEntropy.RectOpt
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Long-cycle widths (rect-limit.md, (3) and (4))

The logarithms of the internal ratios telescope. Summing tangents at their
common geometric mean proves the sharp lower bound. Conversely, the equal
ratios can all be realized by actual widths in (0,1]. The empty middle sum
in dimension three is included throughout.
-/

noncomputable section
namespace Teichmuller

open JointEntropy Real

variable {n : ℕ} {p v : ℝ} {β : ℕ → ℝ}

private lemma width_count (hn : 3 ≤ n) :
    ((Finset.Ico 2 (n-1)).card : ℝ) = (n:ℝ) - 3 := by
  rw [Nat.card_Ico, show n-1-2 = n-3 by omega, Nat.cast_sub hn, Nat.cast_ofNat]

private lemma width_exponent_pos (hn : 3 ≤ n) : 0 < (n:ℝ) - 1 - 1 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h]

private lemma ratio_tangent {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    q * log x + (q - q*log q) ≤ x := by
  have h := log_le_sub_one_of_pos (div_pos hx hq)
  rw [log_div hx.ne' hq.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hq.le
  rw [mul_sub q (x/q), mul_div_cancel₀ _ hq.ne', mul_one] at h'
  linarith only [h']

private lemma width_chain (hn : 3 ≤ n) (hv : 0 < v)
    (hβ : ∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) :
    let k := (n:ℝ) - 1 - 1
    k * (2*β (n-1)/v)^(1/k) ≤
      2*β 2/v + ∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j := by
  intro k
  have hk : 0 < k := width_exponent_pos hn
  have hpos (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ n-1) : 0 < β j :=
    (hβ j (Finset.mem_Icc.mpr ⟨hj, hj'⟩)).1
  have h2 := hpos 2 le_rfl (by omega)
  have hlast := hpos (n-1) (by omega) le_rfl
  let q := (2*β (n-1)/v)^(1/k)
  have hq : 0 < q := by unfold q; positivity
  have hfirst := ratio_tangent (by positivity : 0 < 2*β 2/v) hq
  rw [log_div (by positivity) hv.ne', log_mul (by norm_num) h2.ne'] at hfirst
  have hmid :
      (∑ j ∈ Finset.Ico 2 (n-1), (q * (log (β (j+1)) - log (β j)) + (q - q*log q))) ≤
        ∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hj
    have hj1 := hpos (j+1) (by omega) (by omega)
    have hj0 := hpos j hl hr.le
    rw [← log_div hj1.ne' hj0.ne']
    exact ratio_tangent (div_pos hj1 hj0) hq
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_Ico_sub (fun j => log (β j))
    (by omega : 2 ≤ n-1), Finset.sum_const, nsmul_eq_mul, width_count hn] at hmid
  have hprod : k * log q = log 2 + log (β (n-1)) - log v := by
    unfold q
    rw [log_rpow (by positivity), ← mul_assoc, mul_div_cancel₀ _ hk.ne', one_mul,
      log_div (by positivity) hv.ne', log_mul (by norm_num) hlast.ne']
  change k*q ≤ _
  have h := congrArg (fun x => q*x) hprod
  unfold k at h ⊢
  linarith only [hmid, hfirst, h]

/-- Every legal family of long-cycle widths has price at least (4). -/
theorem rectCap_le_widths (hn : 3 ≤ n) (hv : v ∈ Set.Ioc (0:ℝ) 1)
    (hβ : ∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) :
    rectCap n v ≤ 2*β 2/v + (∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j) +
      2/β (n-1) - (n:ℝ) := by
  have hb := hβ (n-1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  refine le_trans (rectCap_le_cost hn hv hb) ?_
  simp only [rectCost]
  linarith only [width_chain hn hv.1 hβ]

/-- The common ratio q exceeds one. Taking βⱼ = v q^(j-1)/2 achieves the
minimum without violating any intermediate width constraint. -/
theorem rectCap_attained_widths (hn : 3 ≤ n) (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    ∃ β : ℕ → ℝ, (∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) ∧
      2*β 2/v + (∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j) +
        2/β (n-1) - (n:ℝ) = rectCap n v := by
  let b := rectArgmin n v
  let k := (n:ℝ) - 1 - 1
  obtain ⟨hb, hprod, hval, _⟩ := rectArgmin_spec hn hv
  have hk : 0 < k := width_exponent_pos hn
  have hv0 := hv.1
  let q := (2*b/v)^(1/k)
  have hq : 1 < q := one_lt_rpow hprod (by positivity)
  have hq0 := zero_lt_one.trans hq
  let β : ℕ → ℝ := fun j => v * q^(j-1) / 2
  have hlast : β (n-1) = b := by
    have hbase : 0 < 2*b/v := zero_lt_one.trans hprod
    have hcast : ((n-1-1 : ℕ):ℝ) = k := by
      rw [Nat.cast_sub (by omega : 1 ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    unfold β q
    rw [← rpow_mul_natCast hbase.le, hcast, one_div, inv_mul_cancel₀ hk.ne', rpow_one]
    field_simp
  refine ⟨β, ?_, ?_⟩
  · intro j hj
    refine ⟨by unfold β; positivity, le_trans ?_ hb.2⟩
    change β j ≤ b
    rw [← hlast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le
        (Nat.sub_le_sub_right (Finset.mem_Icc.mp hj).2 1)) hv0.le) (by norm_num)
  · have hfirst : 2 * β 2 / v = q := by
      change 2 * (v * q^1 / 2) / v = q
      rw [pow_one]
      field_simp
    have hmid : (∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j) = ((n:ℝ)-3)*q := by
      calc
        _ = ∑ _j ∈ Finset.Ico 2 (n-1), q := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj2 := (Finset.mem_Ico.mp hj).1
          apply (div_eq_iff (by unfold β; positivity : β j ≠ 0)).mpr
          unfold β
          rw [show j+1-1 = j-1+1 by omega, pow_succ]
          ring
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, width_count hn]
    rw [hfirst, hmid, hlast, ← hval]
    change q + ((n:ℝ)-3)*q + 2/b - (n:ℝ) = k*q + 2/b - ((n:ℝ)-1+1)
    unfold k
    ring

/-- Exactly the full-length cycle test: the initially displaced width v may
be restricted to (0,1) since at 1 the height loss vanishes. -/
theorem rect_iff_widths (hn : 3 ≤ n) (hp : 1 ≤ p) :
    p ≤ R n ↔ ∀ (v : ℝ) (β : ℕ → ℝ), v ∈ Set.Ioo (0:ℝ) 1 →
      (∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) →
      heightFactor p v ≤ 2*β 2/v + (∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j) +
        2/β (n-1) - (n:ℝ) := by
  rw [← rect_iff hn hp]
  constructor
  · intro h v β hv hβ
    have hv' : v ∈ Set.Ioc (0:ℝ) 1 := ⟨hv.1, hv.2.le⟩
    exact (h.2 v hv').trans (rectCap_le_widths hn hv' hβ)
  · intro h
    refine ⟨hp, fun v hv => ?_⟩
    rcases hv.2.eq_or_lt with rfl | hlt
    · simpa [heightFactor] using rectCap_lower hn hv
    obtain ⟨β, hβ, heq⟩ := rectCap_attained_widths hn hv
    exact (h v β ⟨hv.1, hlt⟩ hβ).trans_eq heq

/-- Above R n an actual family of legal widths violates the original
long-cycle inequality. This does not assume a geometric realization theorem. -/
theorem violating_widths (hn : 3 ≤ n) (hp : R n < p) :
    ∃ (v : ℝ) (β : ℕ → ℝ), v ∈ Set.Ioo (0:ℝ) 1 ∧
      (∀ j ∈ Finset.Icc 2 (n-1), β j ∈ Set.Ioc (0:ℝ) 1) ∧
      2*β 2/v + (∑ j ∈ Finset.Ico 2 (n-1), β (j+1)/β j) +
        2/β (n-1) - (n:ℝ) < heightFactor p v := by
  have hp1 : 1 ≤ p := by linarith only [hp, (rect_bounds hn).1]
  by_contra! h
  exact hp.not_ge ((rect_iff_widths hn hp1).mpr h)

end Teichmuller
end
