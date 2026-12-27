import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Exact arithmetic for the symmetric rank variety degree formula.  The inequality
uses the reflection of the triangular index set, not a genericity assumption.
Identifying this number with a geometric degree is a separate question.
-/

open Finset
namespace Fawzi.B

/-- The factors are indexed from zero: the paper's denominator i+j-1 is i+j+1 here. -/
noncomputable def degreeProduct (q r : ℕ) : ℝ :=
  ∏ j ∈ range r, ∏ i ∈ range (j+1), (q + (i+j+1 : ℕ) : ℝ) / (i+j+1 : ℕ)

theorem degreeProduct_pos (q r : ℕ) : 0 < degreeProduct q r := by
  unfold degreeProduct
  exact prod_pos fun j _ => prod_pos fun i _ => by positivity

private abbrev TriPair := (_j : ℕ) × ℕ

private def triangle (r : ℕ) : Finset TriPair :=
  (range r).sigma fun j => range (j+1)

private def reflectPair (r : ℕ) (p : TriPair) : TriPair :=
  ⟨r-1-p.2, r-1-p.1⟩

private lemma reflect_mem (r : ℕ) (p : TriPair) (hp : p ∈ triangle r) :
    reflectPair r p ∈ triangle r := by
  simp only [triangle, mem_sigma, mem_range, reflectPair] at hp ⊢
  omega

private lemma reflect_cancel (r : ℕ) (p : TriPair) (hp : p ∈ triangle r) :
    reflectPair r (reflectPair r p) = p := by
  rcases p with ⟨j,i⟩
  simp only [triangle, mem_sigma, mem_range] at hp
  have hi : r-1-(r-1-i) = i := by omega
  have hj : r-1-(r-1-j) = j := by omega
  simp only [reflectPair, hi, hj]

private lemma triangle_card (r : ℕ) : 2 * (triangle r).card = r * (r+1) := by
  simp only [triangle, card_sigma, card_range]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

private noncomputable def factor (q : ℕ) (p : TriPair) : ℝ :=
  (q + (p.2+p.1+1 : ℕ) : ℝ) / (p.2+p.1+1 : ℕ)

private lemma pair_bound {q r s t : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hs : 0 < s) (ht : 0 < t) (hst : s+t=2*r) :
    ((q+r)/r)^2 ≤ (q+s)/s * ((q+t)/t) := by
  field_simp
  rw [show t = 2*r-s by linarith]
  nlinarith only [show 0 ≤ q*(2*r+q)*(s-r)^2 by positivity]

/-- Pair each factor with the reflected one. Their product is bounded
below by the square of the midpoint factor. -/
theorem degreeProduct_square_lower (q r : ℕ) (hr : 0 < r) :
    ((q+r : ℝ)/r)^(r*(r+1)) ≤ (degreeProduct q r)^2 := by
  have hf : ∏ p ∈ triangle r, factor q p = degreeProduct q r := by
    unfold triangle degreeProduct
    rw [prod_sigma]
    rfl
  have hg : (∏ p ∈ triangle r, factor q (reflectPair r p)) =
      ∏ p ∈ triangle r, factor q p :=
    prod_nbij' (reflectPair r) (reflectPair r) (reflect_mem r) (reflect_mem r)
      (reflect_cancel r) (reflect_cancel r) (by intros; rfl)
  rw [← hf, ← triangle_card, pow_mul, ← prod_const, sq (∏ p ∈ triangle r, factor q p)]
  conv_rhs => rhs; rw [← hg]
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_
  intro p hp
  unfold factor
  refine pair_bound (by positivity) (by positivity) (by positivity) (by positivity) ?_
  norm_cast
  simp only [triangle, mem_sigma, mem_range, reflectPair] at hp ⊢
  omega

private lemma log_two_bound : (3:ℝ)/5 ≤ Real.log 2 := by
  have h := Real.log_le_log (show 0 < (5/4:ℝ)^3 by norm_num)
      (show (5/4:ℝ)^3 ≤ 2 by norm_num)
  rw [Real.log_pow] at h
  have h' := Real.one_sub_inv_le_log_of_pos (show 0 < (5/4:ℝ) by norm_num)
  norm_num at h h'
  linarith

/-- For the slightly unbalanced split it suffices to compensate r-q
missing powers of two, using the factor r+1 in twice the triangular number. -/
private lemma adjusted_log {q r : ℝ} (hr : 0 < r) (hqr : q ≤ r) (hbal : 2*r ≤ 3*q) :
    q * Real.log 2 ≤ r * Real.log ((q+r)/r) := by
  have hq : 0 < q := by linarith
  have hx : 0 < (q+r)/r := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hx (show (0:ℝ)<2 by norm_num))
  rw [Real.log_div hx.ne' (by norm_num)] at h
  have h' : -(r-q) * (3/5) ≤ r * (1 - ((q+r)/r/2)⁻¹) := by
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr hqr) (sub_nonneg.mpr hbal)]
  nlinarith only [h', mul_le_mul_of_nonneg_left h hr.le,
    mul_le_mul_of_nonneg_left log_two_bound (sub_nonneg.mpr hqr)]

/-- Uniform estimate, in the exact parameters of the construction. -/
theorem degreeProduct_bound_split {m q r : ℕ} (hm : 15 ≤ m)
    (hq : q = 2*(m/4)) (hr : r = m-q) :
    (2:ℝ)^(m^2) ≤ (degreeProduct q r)^8 := by
  have hr0 : 0 < r := by omega
  have hqr : q ≤ r := by omega
  have hbal : 2*r ≤ 3*q := by omega
  have hsq : m^2 ≤ 4*(r+1)*q := by
    have hsq' : (r-q : ℤ)^2 ≤ 9 := by
      have hlo : (0:ℤ) ≤ r-q := by omega
      have hhi : (r-q : ℤ) ≤ 3 := by omega
      nlinarith
    rw [show m = q+r by omega]
    have hq' : 6 ≤ q := by omega
    zify
    nlinarith
  calc
    (2:ℝ)^(m^2) ≤ 2^(4*(r+1)*q) := pow_le_pow_right₀ (by norm_num) hsq
    _ ≤ (((q+r : ℝ)/r)^(r*(r+1)))^4 := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      simp only [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      have h := adjusted_log (q := q) (r := r) (by positivity)
        (by exact_mod_cast hqr) (by exact_mod_cast hbal)
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (4:ℝ)*(r+1) by positivity)]
    _ ≤ ((degreeProduct q r)^2)^4 :=
      pow_le_pow_left₀ (by positivity) (degreeProduct_square_lower q r hr0) _
    _ = (degreeProduct q r)^8 := by rw [← pow_mul]

theorem degreeProduct_bound (m : ℕ) (hm : 15 ≤ m) :
    (2:ℝ)^(m^2) ≤ (degreeProduct (2*(m/4)) (m-2*(m/4)))^8 :=
  degreeProduct_bound_split hm rfl rfl

theorem nat_bound_of_degreeProduct_le {m d : ℕ} (hm : 15 ≤ m)
    (hd : degreeProduct (2*(m/4)) (m-2*(m/4)) ≤ (d : ℝ)) :
    2^(m^2) ≤ d^8 := by
  have h := (degreeProduct_bound m hm).trans
    (pow_le_pow_left₀ (degreeProduct_pos _ _).le hd 8)
  exact_mod_cast h

private noncomputable abbrev fac (k : ℕ) : ℝ := k.factorial

private lemma fac_pos (k : ℕ) : 0 < fac k :=
  Nat.cast_pos.mpr (Nat.factorial_pos k)

private lemma rising_product (s n : ℕ) :
    ∏ i ∈ range n, (s+1+i : ℕ) = (s+1).ascFactorial n :=
  (Nat.ascFactorial_eq_prod_range _ _).symm

private lemma rising_product_real (s n : ℕ) :
    ∏ i ∈ range n, ((s+1+i : ℕ) : ℝ) = fac (s+n) / fac s := by
  rw [← Nat.cast_prod, rising_product, eq_div_iff (fac_pos s).ne', mul_comm]
  unfold fac
  rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial]

private lemma row_to_factorial (q j : ℕ) :
    (∏ i ∈ range (j+1), (q + (i+j+1 : ℕ) : ℝ) / (i+j+1 : ℕ)) =
      fac (q+2*j+1) * fac j / (fac (q+j) * fac (2*j+1)) := by
  have h₁ (i : ℕ) : (q + (i+j+1 : ℕ) : ℝ) = ((q+j+1+i : ℕ) : ℝ) := by
    norm_cast
    omega
  have h₂ (i : ℕ) : ((i+j+1 : ℕ) : ℝ) = ((j+1+i : ℕ) : ℝ) := by
    norm_cast
    omega
  simp only [h₁]
  simp only [h₂]
  rw [prod_div_distrib, rising_product_real, rising_product_real, div_div_eq_mul_div,
      div_mul_eq_mul_div, ← div_mul_eq_div_div]
  rw [show q+j+(j+1) = q+2*j+1 by omega, show j+(j+1) = 2*j+1 by omega]

private lemma split_even_odd (f : ℕ → ℝ) (r : ℕ) :
    (∏ j ∈ range (2*r), f j) =
      (∏ j ∈ range r, f (2*j)) * ∏ j ∈ range r, f (2*j+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega, prod_range_succ, prod_range_succ,
        ih, prod_range_succ, prod_range_succ]
    ring

private lemma fac_reorder (q r : ℕ) :
    (∏ j ∈ range r, fac (q+j)) * (∏ j ∈ range r, fac (q+r+j)) =
      (∏ j ∈ range r, fac (q+2*j)) * (∏ j ∈ range r, fac (q+2*j+1)) := by
  have h := split_even_odd (fun j => fac (q+j)) r
  rw [two_mul, prod_range_add] at h
  simpa only [add_assoc] using h

/-- Reorder the *entire* triangular product into the factorial product, not
an identity of the individual rows. -/
theorem degreeProduct_factorial (q r : ℕ) :
    degreeProduct q r =
      ∏ j ∈ range r, (((q+r+j).factorial : ℝ) * j.factorial) /
        (((q+2*j).factorial : ℝ) * (2*j+1).factorial) := by
  change degreeProduct q r = ∏ j ∈ range r,
    (fac (q+r+j) * fac j) / (fac (q+2*j) * fac (2*j+1))
  unfold degreeProduct
  simp only [row_to_factorial]
  simp only [prod_div_distrib, prod_mul_distrib]
  have hp (f : ℕ → ℕ) : 0 < ∏ j ∈ range r, fac (f j) := prod_pos fun _ _ => fac_pos _
  apply (div_eq_div_iff (mul_pos (hp (q+·)) (hp (fun j => 2*j+1))).ne'
    (mul_pos (hp (fun j => q + 2*j)) (hp (fun j => 2*j+1))).ne').mpr
  have h := fac_reorder q r
  linear_combination -(∏ j ∈ range r, fac j) * (∏ j ∈ range r, fac (2*j+1)) * h

private lemma choose_real {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) = fac n / (fac k * fac (n-k)) := by
  rw [eq_div_iff (mul_pos (fac_pos k) (fac_pos (n-k))).ne', ← mul_assoc]
  unfold fac
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul_factorial_mul_factorial hk]

private lemma choose_ratio (q r j : ℕ) (hj : j ∈ range r) :
    ((q+r+j).choose (r-j) : ℝ) / (2*j+1).choose j =
      (fac (q+r+j) * fac j / (fac (q+2*j) * fac (2*j+1))) * (fac (j+1) / fac (r-j)) := by
  have hjr := mem_range.mp hj
  rw [choose_real (show r-j ≤ q+r+j by omega), choose_real (show j ≤ 2*j+1 by omega),
      show q+r+j-(r-j) = q+2*j by omega, show 2*j+1-j = j+1 by omega]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, ← div_mul_eq_div_div]
  rw [div_mul_div_comm, mul_assoc, mul_comm (fac (r-j)), mul_assoc (fac (q+r+j))]

/-- The conventional binomial product for symmetric rank ≤ q in size q+r. -/
theorem degreeProduct_binomial (q r : ℕ) :
    degreeProduct q r =
      ∏ j ∈ range r, ((q+r+j).choose (r-j) : ℝ) / (2*j+1).choose j := by
  have h : (∏ j ∈ range r, fac (r-j)) = ∏ j ∈ range r, fac (j+1) := by
    rw [← prod_range_reflect (fun j => fac (j+1)) r]
    refine prod_congr rfl ?_
    intro j hj
    have hjr := mem_range.mp hj
    rw [show r-j = r-1-j+1 by omega]
  rw [prod_congr rfl (choose_ratio q r), prod_mul_distrib, prod_div_distrib
    (fun j => fac (j+1)) (fun j => fac (r-j)), h,
    div_self (prod_pos (s := range r) (f := fun j => fac (j+1)) fun _ _ => fac_pos _).ne',
    mul_one]
  exact degreeProduct_factorial q r

end Fawzi.B
