import JointEntropy.PositivePrice
import JointEntropy.Balanced
import JointEntropy.NegativePrice

/-!
# Cycle prices on the fixed face

The edges are exactly those in actual.md §4 (6). A permutation represents
one or more disjoint simple cycles; fixed points are free. Work at a single
face point and keep the physical return price 2/L - 1. Instead of padding
positive steps with zeros and applying Jensen, use a supporting slope at the
ordinary positive increment divided by r. The *full* return gain remains
separate, which also works with a slope cap greater than one.
-/

noncomputable section
namespace JointEntropy
open Finset

variable {V : Type*} [DecidableEq V] {F r : ℝ} {B : ℝ → ℝ}

/-- The per-edge price after subtracting the unit-box charge. L k = 1. -/
def cyclePrice (k : V) (L : V → ℝ) (F : ℝ) (B : ℝ → ℝ) (i j : V) : ℝ :=
  let u := Real.log (L j / L i)
  if i = j then 0 else if i = k then -1 + u - B (-u)
  else if j = k then 2 / L i - 1
  else u + positivePrice F u - B (-u)

/-- Sum the negative-side costs before choosing the slope for the rises. -/
theorem descent_budget (hF : 1 ≤ F) (hr : 0 < r)
    (hB : ∀ t, 0 ≤ t → B t ≤ r * positivePrice F (t / r))
    (s : Finset V) (t : V → ℝ) (ht : ∀ i, 0 ≤ t i) :
    ∑ i ∈ s, B (t i) ≤ r * positivePrice F ((∑ i ∈ s, t i) / r) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, add_div]
    refine (add_le_add (hB _ (ht i)) ih).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (positivePrice_superadd hF
      (div_nonneg (ht i) hr.le)
      (div_nonneg (sum_nonneg fun j _ => ht j) hr.le)) hr.le

/-- Surplus on the return step after the logarithm and the endpoint
constant have been removed. -/
def returnGain (s : ℝ) : ℝ := 2 * (Real.exp s - 1) - s

@[simp] theorem returnGain_zero : returnGain 0 = 0 := by simp [returnGain]

private def potential (k : V) (x : V → ℝ) (a : ℝ) (i : V) :=
  (1+a) * x i + if i = k then 1 else 0

private def intercept (a : ℝ) : ℝ := (1+a)*Real.log (1+a) - a

private theorem price_step (k : V) (L : V → ℝ) (hk : L k = 1)
    (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hB₀ : ∀ t, t ≤ 0 → B t = 0)
    {a : ℝ} (ha : a ∈ Set.Icc 0 (F-1)) (i j : V) :
    let x := fun i => Real.log (L i)
    let t := max 0 (x i - x j)
    potential k x a j - potential k x a i + a * t -
      (if i ≠ k ∧ j ≠ k ∧ x i < x j then intercept a else 0) - B t +
      (if j = k then returnGain (-x i) - a * (-x i) else 0) ≤
        cyclePrice k L F B i j := by
  intro x t
  have hxk : x k = 0 := by simp [x, hk]
  have hx (i : V) : x i ≤ 0 := Real.log_nonpos (hL i).1.le (hL i).2
  have hlog : Real.log (L j / L i) = x j - x i :=
    Real.log_div (hL j).1.ne' (hL i).1.ne'
  have hB : B (-(x j - x i)) = B t := by
    rw [neg_sub]
    rcases le_total (x i - x j) 0 with h | h
    · rw [show t = 0 from max_eq_left h, hB₀ _ h, hB₀ _ le_rfl]
    · rw [show t = x i - x j from max_eq_right h]
  unfold cyclePrice
  rw [hlog]
  by_cases hij : i = j
  · subst j
    have hz : t = 0 := by simp [t]
    by_cases h : i = k
    · subst i
      simp [hz, hB₀ _ le_rfl, hxk]
    · simp [hz, hB₀ _ le_rfl, h]
  by_cases hi : i = k
  · subst i
    have ht : t = x k - x j := max_eq_right (sub_nonneg.mpr ((hx j).trans_eq hxk.symm))
    simp only [potential, hij, Ne.symm hij, ne_eq, not_true_eq_false, false_and,
      ite_false, ite_true, hB]
    rw [ht]
    linarith
  by_cases hj : j = k
  · subst j
    have ht : t = 0 := max_eq_left (sub_nonpos.mpr ((hx i).trans_eq hxk.symm))
    have he : Real.exp (-x i) = (L i)⁻¹ := by
      rw [Real.exp_neg, show Real.exp (x i) = L i from Real.exp_log (hL i).1]
    simp [potential, hi, hxk, ht, hB₀ _ le_rfl, returnGain, he, div_eq_mul_inv]
    linarith
  simp only [potential, hi, hj, hij, ne_eq, not_false_eq_true, true_and, ite_false, hB]
  rcases lt_or_ge (x i) (x j) with h | h
  · have ht : t = 0 := max_eq_left (sub_nonpos.mpr h.le)
    rw [ite_eq_left h, ht, intercept]
    linarith only [positivePrice_affine_le ha (x j-x i)]
  · have ht : t = x i - x j := max_eq_right (sub_nonneg.mpr h)
    rw [ite_eq_right (not_lt.mpr h), ht, positivePrice, ite_eq_left (sub_nonpos.mpr h)]
    linarith

variable [Fintype V]

/-- No ordinary rise starts at k or at a non-k vertex maximizing x.
This counts rises even when the permutation has many components. -/
private theorem rise_card (k : V) (x : V → ℝ) (σ : Equiv.Perm V)
    (hr : 0 < r) (hn : (Fintype.card V : ℝ) ≤ r + 2) :
    (((univ.filter fun i => i ≠ k ∧ σ i ≠ k ∧ x i < x (σ i)).card : ℕ) : ℝ) ≤ r := by
  let s := univ.filter fun i => i ≠ k ∧ σ i ≠ k ∧ x i < x (σ i)
  change (s.card : ℝ) ≤ r
  by_cases hem : s.Nonempty
  · obtain ⟨i, hi⟩ := hem
    have hne : (univ.erase k).Nonempty :=
      ⟨i, mem_erase.mpr ⟨(mem_filter.mp hi).2.1, mem_univ _⟩⟩
    obtain ⟨m, hm, hmax⟩ := exists_max_image (univ.erase k) x hne
    have hsub : s ⊆ (univ.erase k).erase m := by
      intro j hj
      obtain ⟨hj₁, hj₂, hj₃⟩ := (mem_filter.mp hj).2
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨hj₁, mem_univ _⟩⟩
      intro heq
      subst j
      exact (not_lt.mpr (hmax (σ m) (mem_erase.mpr ⟨hj₂, mem_univ _⟩))) hj₃
    have h := card_le_card hsub
    have hpos := card_pos.mpr hne
    rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ k), card_univ] at h
    rw [card_erase_of_mem (mem_univ k), card_univ] at hpos
    have hn' : s.card + 2 ≤ Fintype.card V := by omega
    have hreal : (s.card : ℝ) + 2 ≤ Fintype.card V := by exact_mod_cast hn'
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty, Nat.cast_zero]
    exact hr.le

/-- Abstract cycle settlement. The certificate uses the total ordinary rise
X and the single return size s separately. There is no slope cap F ≤ 2. -/
theorem cycle_price_of_budget (k : V) (L : V → ℝ) (hk : L k = 1)
    (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hF : 1 ≤ F) (hr : 0 < r) (hn : (Fintype.card V : ℝ) ≤ r + 2)
    (hB₀ : ∀ t, t ≤ 0 → B t = 0)
    (hbudget : ∀ (t : V → ℝ) (X s : ℝ), (∀ i, 0 ≤ t i) → 0 ≤ X → 0 ≤ s →
      (∑ i, t i) = X + s → ∑ i, B (t i) ≤ r * positivePrice F (X/r) + returnGain s)
    (σ : Equiv.Perm V) : 0 ≤ ∑ i, cyclePrice k L F B i (σ i) := by
  let x := fun i => Real.log (L i)
  let t := fun i => max 0 (x i - x (σ i))
  let up := fun i => max 0 (x (σ i) - x i)
  let rise := fun i => i ≠ k ∧ σ i ≠ k ∧ x i < x (σ i)
  let s := -x (σ.symm k)
  let X := ∑ i ∈ univ.erase (σ.symm k), up i
  have hxk : x k = 0 := by simp [x, hk]
  have hs : 0 ≤ s :=
    neg_nonneg.mpr (Real.log_nonpos (hL (σ.symm k)).1.le (hL (σ.symm k)).2)
  have hX : 0 ≤ X := sum_nonneg fun _ _ => le_max_left _ _
  have hu : up (σ.symm k) = s := by simp [up, hxk, show -x (σ.symm k) = s by rfl,
    max_eq_right hs]
  have ht : (∑ i, t i) = X + s := by
    have htel (i : V) : t i - up i = x i - x (σ i) := by
      dsimp only [t, up]
      rcases le_total (x i) (x (σ i)) with hi | hi
      · rw [max_eq_left (sub_nonpos.mpr hi), max_eq_right (sub_nonneg.mpr hi)]
        ring
      · rw [max_eq_left (sub_nonpos.mpr hi), max_eq_right (sub_nonneg.mpr hi), sub_zero]
    have he := sum_congr (s₁ := univ) rfl (fun i _ => htel i)
    rw [sum_sub_distrib, sum_sub_distrib, Equiv.sum_comp σ x, sub_self, sub_eq_zero] at he
    rw [he, ← sum_erase_add _ up (mem_univ (σ.symm k)), hu]
  obtain ⟨a, ha, heq⟩ := positivePrice_attained hF (X/r)
  have hcost := hbudget t X s (fun _ => le_max_left _ _) hX hs ht
  rw [heq, mul_sub, show r * (a * (X / r)) = a * X by field_simp] at hcost
  have hc : 0 ≤ intercept a := by
    have h := positivePrice_affine_le ha 0
    rw [positivePrice_zero] at h
    unfold intercept
    linarith
  have hcount : (∑ i, if rise i then intercept a else 0) ≤ r * intercept a := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (rise_card k x σ hr hn) hc
  have hret : (∑ i, if σ i = k then returnGain (-x i) - a*(-x i) else 0) =
      returnGain s - a*s := by
    simp only [← Equiv.eq_symm_apply, sum_ite_eq', mem_univ, ite_true, s]
  have hsum : (∑ i, (potential k x a (σ i) - potential k x a i + a * t i -
        (if rise i then intercept a else 0) - B (t i) +
        (if σ i = k then returnGain (-x i) - a*(-x i) else 0))) ≤
      ∑ i, cyclePrice k L F B i (σ i) :=
    sum_le_sum fun i _ => price_step k L hk hL hB₀ ha i (σ i)
  rw [sum_add_distrib, hret, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    sum_sub_distrib, Equiv.sum_comp σ (potential k x a), sub_self, zero_add,
    ← mul_sum, ht] at hsum
  change (∑ i, B (t i)) ≤ a*X - r * intercept a + returnGain s at hcost
  linarith only [hcount, hsum, hcost]

/-- The linear shortcut of actual.md §4 is used only for F ≤ 2.
In particular it is *not* used in dimension six. -/
theorem cycle_price_nonneg (k : V) (L : V → ℝ) (hk : L k = 1)
    (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hF : 1 ≤ F) (hF' : F ≤ 2) (hr : 0 < r)
    (hn : (Fintype.card V : ℝ) ≤ r + 2)
    (hB₀ : ∀ t, t ≤ 0 → B t = 0)
    (hB : ∀ t, 0 ≤ t → B t ≤ r * positivePrice F (t / r))
    (σ : Equiv.Perm V) : 0 ≤ ∑ i, cyclePrice k L F B i (σ i) := by
  refine cycle_price_of_budget k L hk hL hF hr hn hB₀ ?_ σ
  intro t X s ht _ hs hsum
  refine (descent_budget hF hr hB univ t ht).trans ?_
  rw [hsum, add_div]
  have j : s ≤ returnGain s := by
    unfold returnGain
    linarith only [Real.add_one_le_exp s]
  have h := positivePrice_slope_le hF (show X/r ≤ X/r + s/r from
    le_add_of_nonneg_right (div_nonneg hs hr.le))
  rw [add_sub_cancel_left] at h
  have h' := mul_le_mul_of_nonneg_left h hr.le
  rw [← mul_assoc, mul_right_comm r, mul_div_cancel₀ _ hr.ne'] at h'
  linarith only [h', j, mul_le_mul_of_nonneg_right hF' hs]

/-- The same prices settle every nonnegative balanced flow on the face.
No cycle decomposition is assumed. -/
theorem balanced_price_nonneg (k : V) (L : V → ℝ) (hk : L k = 1)
    (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hF : 1 ≤ F) (hF' : F ≤ 2) (hr : 0 < r)
    (hn : (Fintype.card V : ℝ) ≤ r + 2)
    (hB₀ : ∀ t, t ≤ 0 → B t = 0)
    (hB : ∀ t, 0 ≤ t → B t ≤ r * positivePrice F (t / r))
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbal : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    0 ≤ ∑ i, ∑ j, w i j * cyclePrice k L F B i j :=
  balanced_of_perm w (cyclePrice k L F B) hw hbal (fun i => by simp [cyclePrice])
    (cycle_price_nonneg k L hk hL hF hF' hr hn hB₀ hB)

/-- seven-normal.md §1: at most seven directions, including the fixed
one. Covers t₀ = T(q) at contact as well as any larger onset. -/
theorem seven_balanced_price {q t₀ : ℝ} (hq : q ∈ Set.Icc (0.774:ℝ) 0.776)
    (hT : sevenThreshold q ≤ t₀)
    (k : V) (L : V → ℝ) (hk : L k = 1) (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hn : Fintype.card V ≤ 7)
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbal : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    0 ≤ ∑ i, ∑ j, w i j * cyclePrice k L 1.776 (negativePrice q t₀ 3.32) i j := by
  have hq₀ : 0 ≤ q := by linarith only [hq.1]
  have ht₀ : 0 ≤ t₀ := by linarith only [(sevenThreshold_bounds hq).1, hT]
  refine balanced_price_nonneg k L hk hL (by norm_num) (by norm_num)
    (r := 5) (by norm_num) ?_ ?_ ?_ w hw hbal
  · norm_num
    exact_mod_cast hn
  · exact fun t ht => negativePrice_of_nonpos hq₀ (by norm_num) ht₀ ht
  · exact fun t _ => negativePrice_cycle_seven ⟨hq₀, hq.2⟩ hT t

/-- The provisional price (q,t₀)=(.7748,.2845) requires no contact
parameters or numerical input. -/
theorem seven_provisional_price
    (k : V) (L : V → ℝ) (hk : L k = 1) (hL : ∀ i, L i ∈ Set.Ioc (0:ℝ) 1)
    (hn : Fintype.card V ≤ 7)
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hbal : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    0 ≤ ∑ i, ∑ j, w i j * cyclePrice k L 1.776 (negativePrice 0.7748 0.2845 3.32) i j := by
  have hq : (0.7748:ℝ) ∈ Set.Icc (0.774:ℝ) 0.776 := by norm_num
  exact seven_balanced_price hq (sevenThreshold_bounds hq).2.le k L hk hL hn w hw hbal

end JointEntropy

