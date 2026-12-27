import Fawzi.BCells
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-! Positive-degree standard exponents split by their exact supports. -/
noncomputable section
namespace Fawzi.B

open Finset Polynomial

abbrev StandardExponent (m q k : ℕ) :=
  {e : Cell m →₀ ℕ // e.degree = k ∧ Standard q e.support}

theorem standardExponent_finite (m q k : ℕ) : Finite (StandardExponent m q k) :=
  by
    have h : {e : Cell m →₀ ℕ | e.degree = k ∧ Standard q e.support}.Finite :=
      (Finsupp.finite_of_degree_eq k).subset fun _ he => he.1
    exact h.to_subtype

variable {m q n k : ℕ}

def standardSupports (m q : ℕ) : Finset (Finset (Cell m)) := by
  classical
  exact univ.filter fun s => Standard q s ∧ s.Nonempty

theorem mem_standardSupports {s : Finset (Cell m)} :
    s ∈ standardSupports m q ↔ Standard q s ∧ s.Nonempty := by
  classical
  simp [standardSupports]

private def exponents (m q k : ℕ) : Finset (Cell m →₀ ℕ) := by
  classical
  exact (univ.finsuppAntidiag k).filter fun e => Standard q e.support

private theorem mem_exponents {e : Cell m →₀ ℕ} :
    e ∈ exponents m q k ↔ e.degree = k ∧ Standard q e.support := by
  classical
  simp [exponents, Finsupp.degree_eq_sum]

private theorem count_fiber (hk : 0 < k) (s : Finset (Cell m)) (hs : s ∈ standardSupports m q) :
    #{e ∈ exponents m q k | e.support = s} = (k - 1).choose (s.card - 1) := by
  have hstd := (mem_standardSupports.mp hs).1
  have hspos := Finset.card_pos.mpr (mem_standardSupports.mp hs).2
  let b : Cell m →₀ ℕ := Finsupp.indicator s fun _ _ => 1
  have hb : b.support = s := by
    ext i
    simp [b, Finsupp.mem_support_iff, Finsupp.indicator_apply]
  have hbd : b.degree = s.card := by
    rw [Finsupp.degree_apply, hb]
    calc
      ∑ i ∈ s, b i = ∑ _ ∈ s, 1 :=
        sum_congr rfl fun _ hi => Finsupp.indicator_of_mem hi _
      _ = s.card := by simp
  have hle {e : Cell m →₀ ℕ} (he : e.support = s) : b ≤ e := by
    intro i
    by_cases hi : i ∈ s
    · have hp := Finsupp.mem_support_iff.mp (he.symm ▸ hi : i ∈ e.support)
      rw [show b i = 1 from Finsupp.indicator_of_mem hi _]
      exact Nat.pos_of_ne_zero hp
    · simp [b, Finsupp.indicator_of_notMem hi]
  by_cases hsk : s.card ≤ k
  · have hcard : #(s.finsuppAntidiag (k - s.card)) =
        #{e ∈ exponents m q k | e.support = s} := by
      apply card_bij (fun e _ => e + b)
      · intro e he
        obtain ⟨(hd : e.degree = k - s.card), hsub⟩ := mem_finsuppAntidiag'.mp he
        have hs' : (e + b).support = s := by
          rw [Finsupp.support_add_eq_union, hb, union_eq_right.mpr hsub]
        rw [mem_filter, mem_exponents, hs', map_add, hbd, hd, Nat.sub_add_cancel hsk]
        exact ⟨⟨rfl, hstd⟩, rfl⟩
      · exact fun _ _ _ _ h => add_right_cancel h
      · intro e he
        rw [mem_filter, mem_exponents] at he
        have h := tsub_add_cancel_of_le (hle he.2)
        refine ⟨e - b, mem_finsuppAntidiag'.mpr ⟨?_, Finsupp.support_tsub.trans he.2.subset⟩, h⟩
        change (e - b).degree = k - s.card
        have hsum := congrArg Finsupp.degree h
        rw [map_add, hbd, he.1.1] at hsum
        omega
    rw [← hcard, card_finsuppAntidiag_nat_eq_choose, Nat.add_sub_of_le hsk]
    exact Nat.choose_symm_of_eq_add (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    apply Finset.card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro e he
    rw [mem_filter, mem_exponents] at he
    have h := Finsupp.degree_mono (hle he.2)
    rw [hbd, he.1.1] at h
    exact hsk h

theorem standardExponent_card (m q : ℕ) (hk : 0 < k) :
    Nat.card (StandardExponent m q k) =
      ∑ s ∈ standardSupports m q, (k - 1).choose (s.card - 1) := by
  let e : StandardExponent m q k ≃ ↥(exponents m q k) :=
    Equiv.subtypeEquivRight fun _ => mem_exponents.symm
  have hmap : Set.MapsTo Finsupp.support (exponents m q k : Set (Cell m →₀ ℕ))
      (standardSupports m q) := by
    intro f hf
    obtain ⟨hd, hs⟩ := mem_exponents.mp hf
    refine mem_standardSupports.mpr ⟨hs, ?_⟩
    by_contra! hempty
    rw [Finsupp.degree_apply, hempty, sum_empty] at hd
    omega
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    card_eq_sum_card_fiberwise hmap]
  exact sum_congr rfl (count_fiber hk)

/-- The polynomial taking value choose(k−1,j) at k ≥ 1. -/
def supportPolynomial (j : ℕ) : Polynomial ℝ :=
  C (j.factorial : ℝ)⁻¹ * (descPochhammer ℝ j).comp (X - C 1)

theorem supportPolynomial_eval (j : ℕ) (hk : 0 < k) :
    (supportPolynomial j).eval (k : ℝ) = ((k - 1).choose j : ℝ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div, Nat.cast_sub hk, Nat.cast_one,
    supportPolynomial, eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C, div_eq_inv_mul]

theorem supportPolynomial_natDegree (j : ℕ) : (supportPolynomial j).natDegree = j := by
  have hne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [supportPolynomial, natDegree_C_mul (inv_ne_zero hne), natDegree_comp,
    descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

theorem supportPolynomial_coeff (j : ℕ) : (supportPolynomial j).coeff j =
    (j.factorial : ℝ)⁻¹ := by
  have hd : ((descPochhammer ℝ j).comp (X - C 1)).natDegree = j := by
    rw [natDegree_comp, descPochhammer_natDegree, natDegree_X_sub_C, mul_one]
  have hm : ((descPochhammer ℝ j).comp (X - C 1)).Monic := by
    rw [Monic.def, leadingCoeff_comp (by rw [natDegree_X_sub_C]; decide),
      (monic_descPochhammer ℝ j).leadingCoeff, (monic_X_sub_C (1 : ℝ)).leadingCoeff,
      one_pow, one_mul]
  have hc := hm.leadingCoeff
  rw [leadingCoeff, hd] at hc
  rw [supportPolynomial, coeff_C_mul, hc, mul_one]

def standardHilbert (m q : ℕ) : Polynomial ℝ :=
  ∑ s ∈ standardSupports m q, supportPolynomial (s.card - 1)

theorem standardHilbert_eval (m q : ℕ) (hk : 0 < k) :
    (standardHilbert m q).eval (k : ℝ) = Nat.card (StandardExponent m q k) := by
  rw [standardHilbert, eval_finsetSum, standardExponent_card m q hk, Nat.cast_sum]
  exact sum_congr rfl fun _ _ => supportPolynomial_eval _ hk

theorem standardHilbert_natDegree
    (h : ∀ s : Finset (Cell m), Standard q s → s.card ≤ n) :
    (standardHilbert m q).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro s hs
  rw [supportPolynomial_natDegree]
  exact Nat.sub_le_sub_right (h s (mem_standardSupports.mp hs).1) _

theorem standardHilbert_coeff (hn : 0 < n)
    (h : ∀ s : Finset (Cell m), Standard q s → s.card ≤ n) :
    (standardHilbert m q).coeff (n - 1) =
      (Nat.card {s : Finset (Cell m) // Standard q s ∧ s.card = n} : ℝ) /
        (n - 1).factorial := by
  classical
  have htop : (standardSupports m q).filter (fun s => s.card = n) =
      univ.filter (fun s : Finset (Cell m) => Standard q s ∧ s.card = n) := by
    ext s
    simp only [mem_filter, mem_standardSupports, mem_univ, true_and]
    exact ⟨fun hs => ⟨hs.1.1, hs.2⟩, fun hs =>
      ⟨⟨hs.1, card_pos.mp (hs.2.symm ▸ hn)⟩, hs.2⟩⟩
  rw [standardHilbert, finsetSum_coeff, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← htop, div_eq_mul_inv, ← nsmul_eq_mul, ← sum_const, sum_filter]
  apply sum_congr rfl
  intro s hs
  split
  · rename_i he
    rw [he, supportPolynomial_coeff]
  · rename_i he
    have h1 := h s (mem_standardSupports.mp hs).1
    have h2 := card_pos.mpr (mem_standardSupports.mp hs).2
    apply coeff_eq_zero_of_natDegree_lt
    rw [supportPolynomial_natDegree]
    omega

end Fawzi.B
