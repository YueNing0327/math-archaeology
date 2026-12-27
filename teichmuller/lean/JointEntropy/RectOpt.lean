import JointEntropy.Rectangle

/-!
Exact optimization in the last width, high-limit/rect-limit.md §2.
The previous AM–GM reduction is not a hypothesis of these scalar results.
For m = n-1 the first m-1 equalized factors have value x, and the last
factor is y = 2/b. The constraint on the last width is exactly y ≥ 2.
-/

noncomputable section
namespace Teichmuller

/-- Price after equalizing the first m-1 factors in (3). -/
def rectCost (n : ℕ) (v b : ℝ) : ℝ :=
  let m := (n : ℝ) - 1
  (m-1) * (2*b/v)^(1/(m-1)) + 2/b - (m+1)

/-- The last width attaining the price in (4). -/
def rectArgmin (n : ℕ) (v : ℝ) : ℝ :=
  let m := (n : ℝ) - 1
  if v ≤ (2:ℝ)^(2-m) then 2 / (4/v)^(1/m) else 1

open Real

private lemma log_tangent_strict {x q : ℝ} (hx : 0 < x) (hq : 0 < q) (hne : x ≠ q) :
    q * (log x - log q) < x - q := by
  have h := log_lt_sub_one_of_pos (div_pos hx hq) (mt (div_eq_one_iff_eq hq.ne').mp hne)
  rw [log_div hx.ne' hq.ne'] at h
  calc
    _ < q * (x/q - 1) := mul_lt_mul_of_pos_left h hq
    _ = _ := by rw [mul_sub, mul_div_cancel₀ _ hq.ne', mul_one]

private lemma log_tangent {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    q * (log x - log q) ≤ x - q := by
  rcases eq_or_ne x q with rfl | h
  · simp
  exact (log_tangent_strict hx hq h).le

private lemma log_root {z k : ℝ} (hz : 0 < z) (hk : 0 < k) :
    k * log (z ^ (1/k)) = log z := by
  rw [log_rpow hz, ← mul_assoc, mul_div_cancel₀ _ hk.ne', one_mul]

private lemma log_product {v b k : ℝ} (hv : 0 < v) (hb : 0 < b) (hk : 0 < k) :
    k * log ((2*b/v) ^ (1/k)) + log (2/b) = log (4/v) := by
  rw [log_root (by positivity) hk, ← log_mul (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

/-- Supporting lines of the exponential at the candidate factors q and z.
If z is not equal to q it is pinned to the boundary z=2 ≥ q. -/
private lemma strict_comparison {k x y q z : ℝ} (hk : 0 < k) (hx : 0 < x) (hy : 2 ≤ y)
    (hq : 0 < q) (hz : 2 ≤ z) (hcase : z = q ∨ (z = 2 ∧ q ≤ 2))
    (he : k * log x + log y = k * log q + log z) (hne : y ≠ z) :
    k*q + z < k*x + y := by
  have hy' : 0 < y := by linarith only [hy]
  have hz' : 0 < z := by linarith only [hz]
  have hsign : 0 ≤ (z-q)*(log y - log z) := by
    rcases hcase with rfl | ⟨rfl, h⟩
    · simp
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hz' hy))
  have h1 := mul_le_mul_of_nonneg_left (log_tangent hx hq) hk.le
  have h2 := log_tangent_strict hy' hz' hne
  linarith only [h1, h2, hsign, congrArg (fun t => q*t) he]

/-- The product identity plus the lower constraint on z give a certificate
valid simultaneously for all positive widths up to 1. -/
private theorem optimal_factors {m v q z : ℝ} (hm : 1 < m) (hv : 0 < v)
    (hq : 1 < q) (hz : 2 ≤ z) (hcase : z = q ∨ (z = 2 ∧ q ≤ 2))
    (he : (m-1)*log q + log z = log (4/v)) :
    let f := fun b : ℝ => (m-1)*(2*b/v)^(1/(m-1)) + 2/b - (m+1)
    let w := (m-1)*q + z - (m+1)
    2/z ∈ Set.Ioc (0:ℝ) 1 ∧ 1 < 2*(2/z)/v ∧ f (2/z) = w ∧
      ∀ b ∈ Set.Ioc (0:ℝ) 1, b ≠ 2/z → w < f b := by
  intro f w
  have hk := sub_pos.mpr hm
  have hz' : 0 < z := by linarith only [hz]
  have hq' := zero_lt_one.trans hq
  have hb : 0 < 2/z := by positivity
  have hinv : 2/(2/z) = z := by field_simp
  have hroot : (2*(2/z)/v)^(1/(m-1)) = q := by
    have h := log_product hv hb hk
    rw [hinv, ← he] at h
    apply log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr hq')
    exact mul_left_cancel₀ hk.ne' (add_right_cancel h)
  refine ⟨⟨hb, (div_le_one hz').mpr hz⟩, ?_, ?_, ?_⟩
  · have hx : 1 < (2*(2/z)/v)^(1/(m-1)) := hroot.symm ▸ hq
    rcases (one_lt_rpow_iff_of_pos (by positivity)).mp hx with h | h
    · exact h.1
    · exact False.elim ((not_lt_of_ge (by positivity : 0 ≤ 1/(m-1))) h.2)
  · unfold f w
    rw [hroot, hinv]
  · intro b hb' hne
    have hpos := hb'.1
    have hy : 2 ≤ 2/b := (le_div_iff₀ hpos).mpr (by linarith only [hb'.2])
    have hneq : 2/b ≠ z := by
      intro heq
      apply hne
      rw [eq_div_iff hz'.ne', mul_comm]
      exact ((div_eq_iff hpos.ne').mp heq).symm
    exact sub_lt_sub_right
      (strict_comparison hk (by positivity) hy hq' hz hcase
        ((log_product hv hpos hk).trans he.symm) hneq) _

private lemma two_mul_log_two : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
  ring

variable {n : ℕ} {v b : ℝ}

private lemma one_lt_dim (hn : 3 ≤ n) : 1 < (n : ℝ) - 1 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hn']

/-- Exact optimizer, admissibility, and strict optimality off the optimizer.
The first ratio product is strictly greater than 1 at the optimizer. -/
theorem rectArgmin_spec (hn : 3 ≤ n) (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    rectArgmin n v ∈ Set.Ioc (0:ℝ) 1 ∧ 1 < 2*rectArgmin n v/v ∧
    rectCost n v (rectArgmin n v) = rectCap n v ∧
    ∀ b ∈ Set.Ioc (0:ℝ) 1, b ≠ rectArgmin n v → rectCap n v < rectCost n v b := by
  let m := (n:ℝ) - 1
  have hm : 1 < m := one_lt_dim hn
  have hm0 := zero_lt_one.trans hm
  have hk := sub_pos.mpr hm
  have hv0 := hv.1
  have ht : (0:ℝ) < 2 := by norm_num
  have hf : 0 < 4/v := by positivity
  have hs : 0 < 2/v := by positivity
  by_cases h : v ≤ (2:ℝ)^(2-m)
  · let q := (4/v)^(1/m)
    have he : (m-1)*log q + log q = log (4/v) := by
      linarith only [show m * log q = log (4/v) from log_root hf hm0]
    have hq : 2 ≤ q := by
      have hlog := (le_rpow_iff_log_le hv0 ht).mp h
      rw [log_div (by norm_num) hv0.ne', two_mul_log_two] at he
      apply (log_le_log_iff ht (rpow_pos_of_pos hf _)).mp
      change log 2 ≤ log q
      apply le_of_mul_le_mul_left _ hm0
      linarith only [he, hlog]
    have hop := optimal_factors hm hv0 (by linarith only [hq] : 1 < q) hq (Or.inl rfl) he
    have hid : (m-1)*q + q - (m+1) = m*(q-1)-1 := by ring
    simp only [hid] at hop
    simpa only [rectArgmin, rectCost, rectCap, ← show m = (n:ℝ) - 1 from rfl, ite_eq_left h] using hop
  · let q := (2/v)^(1/(m-1))
    have he : (m-1)*log q + log 2 = log (4/v) := by
      have hroot : (m-1)*log q = log (2/v) := log_root hs hk
      rw [hroot, log_div ht.ne' hv0.ne', log_div (by norm_num) hv0.ne', two_mul_log_two]
      ring
    have hq : q ≤ 2 := by
      have hlog := lt_of_not_ge h
      rw [← log_lt_log_iff (by positivity) hv0, log_rpow ht] at hlog
      rw [log_div (by norm_num) hv0.ne', two_mul_log_two] at he
      apply (log_le_log_iff (rpow_pos_of_pos hs _) ht).mp
      change log q ≤ log 2
      apply le_of_mul_le_mul_left _ hk
      linarith only [he, hlog]
    have hq1 : 1 < q :=
      one_lt_rpow ((lt_div_iff₀ hv0).mpr (by linarith only [hv.2])) (by positivity)
    have hop := optimal_factors hm hv0 hq1 (le_refl 2) (Or.inr ⟨rfl, hq⟩) he
    have hid : (m-1)*q + 2 - (m+1) = (m-1)*(q-1) := by ring
    simp only [hid, div_self ht.ne'] at hop
    simpa only [rectArgmin, rectCost, rectCap, ← show m = (n:ℝ) - 1 from rfl, ite_eq_right h] using hop

theorem rectCap_le_cost (hn : 3 ≤ n) (hv : v ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) : rectCap n v ≤ rectCost n v b := by
  obtain ⟨_, _, hval, hstrict⟩ := rectArgmin_spec hn hv
  rcases eq_or_ne b (rectArgmin n v) with rfl | hne
  · exact hval.ge
  exact (hstrict _ hb hne).le

/-- Closed form (4) is a minimum of the price on the half-open interval,
not merely its infimum. -/
theorem rectCap_isLeast (hn : 3 ≤ n) (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    IsLeast (rectCost n v '' (Set.Ioc (0:ℝ) 1)) (rectCap n v) := by
  obtain ⟨hadm, _, hval, _⟩ := rectArgmin_spec hn hv
  refine ⟨⟨_, hadm, hval⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  exact rectCap_le_cost hn hv hb

/-- Diluting the same nonzero logarithmic mass over more factors is
strictly cheaper. This is the strict AM–GM comparison with extra ones. -/
private lemma root_cost_strict {k K z : ℝ} (hk : 0 < k) (hkK : k < K) (hz : 1 < z) :
    K * (z^(1/K) - 1) < k * (z^(1/k) - 1) := by
  have hK := hk.trans hkK
  have hz0 := zero_lt_one.trans hz
  let x := z^(1/k)
  let y := z^(1/K)
  have hx : 0 < x := rpow_pos_of_pos hz0 _
  have hy : 1 < y := one_lt_rpow hz (by positivity)
  have hy0 := zero_lt_one.trans hy
  have he : k*log x = K*log y := (log_root hz0 hk).trans (log_root hz0 hK).symm
  have h1 := mul_le_mul_of_nonneg_left (log_tangent hx hy0) hk.le
  have h2 := mul_lt_mul_of_pos_left (log_tangent_strict zero_lt_one hy0 hy.ne)
    (sub_pos.mpr hkK)
  rw [log_one] at h2
  change K * (y-1) < k * (x-1)
  linarith only [h1, h2, congrArg (fun t => y*t) he]

/-- At fixed v, increasing the ambient dimension strictly decreases the cap.
Reuse the old minimizing width as a test at the larger dimension. -/
theorem rectCap_strictAntiOn (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    StrictAntiOn (fun n : ℕ => rectCap n v) (Set.Ici 3) := by
  intro n hn N hN hlt
  obtain ⟨hadm, hmass, hval, _⟩ := rectArgmin_spec hn hv
  refine (rectCap_le_cost hN hv hadm).trans_lt ?_
  change rectCost N v (rectArgmin n v) < rectCap n v
  rw [← hval]
  have hd : (n : ℝ) - 1 - 1 < (N : ℝ) - 1 - 1 := by
    have h : (n : ℝ) < (N : ℝ) := by exact_mod_cast hlt
    linarith only [h]
  have h := root_cost_strict (sub_pos.mpr (one_lt_dim hn)) hd hmass
  simp only [rectCost]
  linarith only [h]

theorem rectCap_antitoneOn (hv : v ∈ Set.Ioc (0:ℝ) 1) :
    AntitoneOn (fun n : ℕ => rectCap n v) (Set.Ici 3) :=
  (rectCap_strictAntiOn hv).antitoneOn

end Teichmuller
end
