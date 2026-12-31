/-
SPDX-License-Identifier: Apache-2.0
Moments of a uniform-subset first rank. Pascal recursion replaces an integral.
-/
import SymmetricPrice

open Filter Finset RankRead RankRead.Law
noncomputable section
namespace HarmonicMenu

def conv (f : ℕ → ℝ) (n k : ℕ) :=
  ∑ j ∈ range n, ((n-1-j).choose k : ℝ) * f j

theorem conv_step (f : ℕ → ℝ) (n k : ℕ) :
    conv f (n+1) (k+1) = conv f n k + conv f n (k+1) := by
  rw [conv,sum_range_succ,conv,conv,← sum_add_distrib]
  simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.choose_zero_succ,Nat.cast_zero,
    zero_mul,add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [show n-i = n-1-i+1 by have := mem_range.mp hi; omega, Nat.choose_succ_succ',
    Nat.cast_add,add_mul]

theorem conv_zero_step (f : ℕ → ℝ) (n : ℕ) : conv f (n+1) 0 = conv f n 0 + f n := by
  simp only [conv,Nat.choose_zero_right,Nat.cast_one,one_mul,sum_range_succ]

theorem choose_ratio (n k : ℕ) :
    ((n+1).choose (k+1) : ℝ) / (n+1 : ℝ) = (n.choose k : ℝ) / (k+1 : ℝ) := by
  rw [div_eq_div_iff (by positivity : (n+1 : ℝ) ≠ 0) (by positivity : (k+1 : ℝ) ≠ 0)]
  exact_mod_cast ((Nat.choose_succ_right_eq (n+1) k).trans (Nat.choose_mul_succ_eq n k).symm)

theorem conv_mean (n k : ℕ) :
    conv (fun j => (j : ℝ)+1) n k = (n+1).choose (k+2) := by
  induction n generalizing k with
  | zero => simp [conv,Nat.choose_eq_zero_of_lt (show 1 < k+2 by omega)]
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [conv_zero_step,h,Nat.choose_succ_succ' (n+1) 1,
        Nat.choose_one_right,Nat.cast_add,Nat.cast_add,Nat.cast_one,add_comm]
    | succ k =>
      rw [conv_step,ih,ih,Nat.choose_succ_succ' (n+1) (k+2),Nat.cast_add]

theorem conv_harmonic (n k : ℕ) :
    conv h n k = (n.choose (k+1) : ℝ) * (h n - h (k+1)) := by
  induction n generalizing k with
  | zero => simp [conv]
  | succ n ih =>
    cases k with
    | zero =>
      rw [conv_zero_step,ih,Nat.choose_one_right,
        Nat.choose_one_right,h_step n,Nat.cast_add,Nat.cast_one]
      have hh : h 1 = 1 := by rw [h_step 0,h_zero]; norm_num
      rw [hh]
      field_simp
      ring
    | succ k =>
      rw [conv_step,ih,ih,h_step n,h_step (k+1)]
      have he := choose_ratio n (k+1)
      rw [Nat.cast_add,Nat.cast_one,Nat.choose_succ_succ',Nat.cast_add] at he
      rw [Nat.choose_succ_succ']
      simp only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at he ⊢
      linarith only [he]

theorem rankLayer_cost {n : ℕ} (k : Fin n) :
    average (rankLayer k) = h n - h (k.val + 1) := by
  have hc : 0 < (n.choose (k.val+1) : ℝ) := by exact_mod_cast Nat.choose_pos k.isLt
  calc
    _ = conv h n k.val / n.choose (k.val + 1) := by
      rw [conv,← Fin.sum_univ_eq_sum_range,div_eq_mul_inv,sum_mul,average,E]
      refine sum_congr rfl fun j _ => ?_
      rw [rankLayer_mass,RankRead.B,div_eq_mul_inv,mul_right_comm]
    _ = _ := by rw [conv_harmonic,mul_div_cancel_left₀ _ hc.ne']

theorem rankLayer_mean {n : ℕ} (k : Fin n) :
    (rankLayer k).E (fun j => j.val + 1) = (n+1 : ℝ) / ((k.val : ℝ)+1+1) := by
  have hc : 0 < (n.choose (k.val+1) : ℝ) := by exact_mod_cast Nat.choose_pos k.isLt
  calc
    _ = conv (fun j => (j : ℝ)+1) n k.val / n.choose (k.val + 1) := by
      rw [conv,← Fin.sum_univ_eq_sum_range,div_eq_mul_inv,sum_mul,E]
      refine sum_congr rfl fun j _ => ?_
      rw [rankLayer_mass,RankRead.B,div_eq_mul_inv,mul_right_comm]
    _ = _ := by
      rw [conv_mean,div_eq_div_iff hc.ne' (by positivity)]
      have he := choose_ratio n (k.val+1)
      rw [div_eq_div_iff (by positivity) (by positivity),Nat.cast_add,Nat.cast_one] at he
      exact he.trans (mul_comm _ _)

/-- The difference between logarithmic and harmonic prices is a boundary term. -/
theorem correction {n : ℕ} (k : Fin n) :
    0 ≤ price k - average (rankLayer k) ∧
    price k - average (rankLayer k) ≤ 1 / (k.val + 1 : ℝ) := by
  let a := fun i : ℕ => h (i+1) - Real.log (i+1 : ℝ)
  let b := fun i : ℕ => h i - Real.log (i+1 : ℝ)
  have ha : Antitone a := by
    apply antitone_nat_of_succ_le
    intro i
    have hx : 0 < (i+1 : ℝ) := by positivity
    have hy : 0 < (i+1 : ℝ)+1 := by positivity
    have he := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne', show (i+1 : ℝ)/(i+1+1)-1 = -(1 / (i+1+1 : ℝ))
      by field_simp; ring] at he
    dsimp only [a]
    rw [h_step (i+1),Nat.cast_add,Nat.cast_one]
    linarith only [he]
  have hb : Monotone b := by
    apply monotone_nat_of_le_succ
    intro i
    have hx : 0 < (i+1 : ℝ) := by positivity
    have hy : 0 < (i+1 : ℝ)+1 := by positivity
    have he := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne',show (i+1+1 : ℝ)/(i+1)-1 = 1 / (i+1 : ℝ)
      by field_simp; ring] at he
    dsimp only [b]
    rw [h_step i,Nat.cast_add,Nat.cast_one]
    linarith only [he]
  have hkn : k.val ≤ n-1 := by have := k.isLt; omega
  have hn : (n-1)+1 = n := by have := k.isLt; omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  have h1 := ha hkn
  have h2 := hb hkn
  have h3 := (h_strict.monotone (Nat.sub_le n 1))
  dsimp only [a] at h1
  dsimp only [b] at h2
  rw [← Nat.cast_add_one (n-1),hn] at h2
  rw [hn,← Nat.cast_add_one (n-1),hn] at h1
  rw [price, rankLayer_cost, Real.log_div hn'.ne' (by positivity)]
  constructor
  · linarith only [h1]
  · linarith only [h2,h3,h_step k.val]

theorem cost_bridge {n : ℕ} (a : Law (Fin n)) :
    0 ≤ a.E price - average (profile a) ∧
    a.E price - average (profile a) ≤
      2 / (n+1 : ℝ) * (profile a).E (fun i => (i.val : ℝ) + 1) := by
  have he : average (profile a) = a.E (fun k => average (rankLayer k)) := by
    rw [average,profile,E_mix]
    rfl
  rw [he,← E_sub,profile,E_mix,← E_mul]
  constructor
  · exact (a.E_const 0).symm.le.trans (a.E_mono fun k _ => (correction k).1)
  · refine a.E_mono fun k _ => (correction k).2.trans ?_
    rw [rankLayer_mean]
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) k.val]

theorem rank_control {n : ℕ} (p : Law (Fin n)) {d : ℕ} (hd : 0 < h d) :
    2 / (n+1 : ℝ) * p.E (fun i => (i.val : ℝ)+1) ≤
      (2*d : ℝ)/(n+1 : ℝ) + 2 / h d * average p := by
  rw [average,← E_mul,← E_mul,← p.E_const ((2*d : ℝ)/(n+1 : ℝ)),← E_add]
  refine p.E_mono fun i _ => ?_
  rcases lt_or_ge i.val d with hlt|hle
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity) (h_nonneg _)))
    have hle' : (i.val : ℝ)+1 ≤ d := by exact_mod_cast hlt
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle' (by positivity)) (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hi : (i.val : ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ i.isLt.le
    calc
      _ ≤ 2 / (n+1 : ℝ) * ((n:ℝ)+1) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 2 / h d * h d := by rw [div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (h_strict.monotone hle) (by positivity)

/-- Uniform convergence of fractional cost to rank-harmonic cost over every
bounded-budget class. This is a bound for all mixtures, not just Gibbs laws. -/
theorem uniform_cost {t ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : Law (Fin n), a.E price ≤ t →
      a.E price - average (profile a) < ε := by
  obtain ⟨d,hbig,hd⟩ := ((h_top.eventually (eventually_gt_atTop (4*t/ε))).and
    (h_top.eventually (eventually_gt_atTop 0))).exists
  obtain ⟨N,hN⟩ := exists_nat_gt (4*d/ε)
  refine ⟨N,fun n hn a ha => ?_⟩
  have he : average (profile a) ≤ t := (sub_nonneg.mp (cost_bridge a).1).trans ha
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2*d : ℝ)/(n+1 : ℝ) < ε/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hn' hε.le,(div_lt_iff₀ hε).mp hN,hε]
  have h2 : 2/h d * average (profile a) < ε/2 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
    linarith only [(div_lt_iff₀ hε).mp hbig,he]
  refine lt_of_le_of_lt ((cost_bridge a).2.trans (rank_control _ hd)) ?_
  linarith only [h1,h2]

end HarmonicMenu
