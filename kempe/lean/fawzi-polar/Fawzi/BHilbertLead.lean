import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


/-! Hilbert-function comparison in the presence of a fixed shift.
No asymptotic assumption on the lower coefficients is needed. -/

noncomputable section
namespace Fawzi.B
open Polynomial Filter Topology

/-- Hilbert function of a degree-d hypersurface in projective n-space,
in the range k ≥ d (small indices are not used). -/
def hypersurfaceHilbert (n d k : ℕ) : ℕ :=
  (k+n).choose n - (k-d+n).choose n

theorem normalized_polynomial_limit {S : Polynomial ℝ} {r : ℕ} (hS : S.natDegree ≤ r) :
    Tendsto (fun k : ℕ => S.eval (k:ℝ) / (k:ℝ)^r) atTop (𝓝 (S.coeff r)) := by
  by_cases hs : S = 0
  · simp [hs]
  rcases hS.eq_or_lt with he | hl
  · have hd : S.degree = ((X:Polynomial ℝ)^r).degree := by
      rw [degree_eq_natDegree hs, he, degree_X_pow]
    have ht := (div_tendsto_atTop_leadingCoeff_div_of_degree_eq hd).comp
      tendsto_natCast_atTop_atTop
    rw [leadingCoeff_X_pow, div_one] at ht
    simpa only [Function.comp_def, eval_pow, eval_X,
      leadingCoeff, he] using ht
  · have hd : S.degree < ((X:Polynomial ℝ)^r).degree :=
      degree_lt_degree (by rwa [natDegree_X_pow])
    have ht := (div_tendsto_atTop_zero_of_degree_lt hd).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, coeff_eq_zero_of_natDegree_lt hl, eval_pow, eval_X] using ht

theorem shifted_choose_limit (b d r : ℕ) :
    Tendsto (fun k : ℕ => ((k+b-d+r).choose r : ℝ) / (k:ℝ)^r) atTop
      (𝓝 (1 / (r.factorial : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : Tendsto (fun k : ℕ => ((k+b-d+r+1:ℕ) : ℝ) / (k:ℝ)) atTop (𝓝 1) := by
      have hz := (tendsto_const_nhds (x := (b:ℝ) - d + r + 1)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
      have h := (tendsto_const_nhds (x := (1:ℝ))).add hz
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop d, eventually_gt_atTop 0] with k hk hkp
      have hne : (k:ℝ) ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : d ≤ k+b), Nat.cast_add,
        Nat.cast_one]
      field_simp
      ring
    have h := (hs.mul ih).div_const ((r:ℝ)+1)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [one_mul, show 1 / (r.factorial:ℝ) / ((r:ℝ)+1) =
      1 / (((r:ℝ)+1) * (r.factorial:ℝ)) by simp [div_eq_mul_inv, mul_inv_rev]] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have he := congrArg (fun t : ℕ => (t:ℝ)) (Nat.add_one_mul_choose_eq (k+b-d+r) r)
    change (((k+b-d+r+1) * (k+b-d+r).choose r : ℕ) : ℝ) =
      (((k+b-d+r+1).choose (r+1) * (r+1) : ℕ) : ℝ) at he
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add r, Nat.cast_one] at he
    rw [← Nat.add_assoc (k+b-d) r 1, pow_succ]
    field_simp
    exact he.trans (mul_comm _ _)






theorem cast_hypersurfaceHilbert (n d k : ℕ) :
    (hypersurfaceHilbert n d k : ℝ) = ((k+n).choose n : ℝ) - ((k-d+n).choose n : ℝ) :=
  Nat.cast_sub (Nat.choose_le_choose n (by omega))

/-- Any fixed shift b has the same normalized limit. Pascal gives one new
binomial term every time the hypersurface degree increases by one. -/
theorem hypersurfaceHilbert_limit (r b d : ℕ) :
    Tendsto (fun k : ℕ => (hypersurfaceHilbert (r+1) d (k+b) : ℝ) / (k:ℝ)^r)
      atTop (𝓝 ((d:ℝ) / r.factorial)) := by
  induction d with
  | zero => simp [hypersurfaceHilbert]
  | succ d ih =>
    have h := ih.add (shifted_choose_limit b d r)
    rw [← add_div, ← Nat.cast_succ] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop d] with k hk
    rw [← add_div, cast_hypersurfaceHilbert, cast_hypersurfaceHilbert,
      show k+b-d+(r+1) = k+b-d+r+1 by omega,
      show k+b-(d+1)+(r+1) = k+b-d+r by omega,
      Nat.choose_succ_succ' (k+b-d+r) r, Nat.cast_add]
    ring

theorem hilbert_lead {S : Polynomial ℝ} {n b d : ℕ} (hn : 0 < n)
    (hS : S.natDegree ≤ n - 1)
    (h : ∀ᶠ k : ℕ in atTop, (hypersurfaceHilbert n d k : ℝ) ≤ S.eval (k:ℝ) ∧
      S.eval (k:ℝ) ≤ (hypersurfaceHilbert n d (k+b) : ℝ)) :
    S.coeff (n-1) = (d:ℝ) / (n-1).factorial := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply tendsto_nhds_unique (normalized_polynomial_limit hS)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hypersurfaceHilbert_limit r 0 d) (hypersurfaceHilbert_limit r b d)
  · filter_upwards [h] with k hk
    exact div_le_div_of_nonneg_right hk.1 (by positivity)
  · filter_upwards [h] with k hk
    exact div_le_div_of_nonneg_right hk.2 (by positivity)

end Fawzi.B
