import JointEntropy.FlowBalance
import JointEntropy.SixEnvelope
import JointEntropy.MidPrice
import JointEntropy.FiveTransfer

/-! Assemble the row lower bounds *after* integration. All flows are the
actual marginals of the normalized coefficient table. In particular, the
six-dimensional result uses the return-edge dual, not a unit slope cap. -/
noncomputable section
open MeasureTheory Set JointEntropy
namespace Teichmuller
variable {n : ℕ} {a : Table n} {p : ℝ}

/-- The three entries before subtracting Fᵢ in the ledger of §2.3.
The diagonal entry is irrelevant (marginal i i = 0). -/
def rowQuote (k : Fin n) (L : Point n) (F : ℝ) (B : ℝ → ℝ) (i j : Fin n) :=
  let u := Real.log (L j / L i)
  if i = k then u - B (-u)
  else if j = k then 2 / L i
  else 1 + u + positivePrice F u - B (-u)

def rowInvoice (a : Table n) (p : ℝ) (k : Fin n) (F : ℝ) (B : ℝ → ℝ)
    (i : Fin n) (L : Point n) :=
  edgeMean a p i i + ∑ j, marginal a p i j * rowQuote k L F B i j

theorem rowInvoice_sub (ha : Positive a) (hp : 1 ≤ p) (k : Fin n)
    (F : ℝ) (B : ℝ → ℝ) (i : Fin n) (L : Point n) :
    rowInvoice a p k F B i L - rowMean a p i =
      ∑ j, marginal a p i j * cyclePrice k L F B i j := by
  rw [rowInvoice, rowMean_eq ha hp, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j; simp [marginal]
  simp only [cyclePrice, rowQuote, ite_eq_right he]
  split_ifs <;> ring

def PriceSafe (a : Table n) (p F : ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ (k : Fin n) (L : Point n), L k = 1 → (∀ i, L i ∈ Ioc (0:ℝ) 1) →
    0 ≤ ∑ i, ∑ j, marginal a p i j * cyclePrice k L F B i j

theorem InBalance.mid_safe (hb : InBalance a p) (ha : Positive a)
    (hp : 1 ≤ p) (hn : 11 ≤ n) : PriceSafe a p 1.377 (midB ((n:ℝ)-2)) := by
  intro k L hk hL
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  exact mid_balanced_price (by linarith only [hn']) k L hk hL
    (by rw [Fintype.card_fin]; linarith) _ (marginal_nonneg ha hp) hb

theorem six_safe {a : Table 6} (hb : InBalance a p) (ha : Positive a)
    (hp : 1 ≤ p) : PriceSafe a p 2.0472 sixNegative :=
  fun k L hk hL => six_concrete_balanced k L hk hL (by simp) _ (marginal_nonneg ha hp) hb

theorem seven_safe {a : Table 7} {q t₀ : ℝ} (hb : InBalance a p) (ha : Positive a)
    (hp : 1 ≤ p) (hq : q ∈ Icc (0.774:ℝ) 0.776) (ht : sevenThreshold q ≤ t₀) :
    PriceSafe a p 1.776 (negativePrice q t₀ 3.32) :=
  fun k L hk hL => seven_balanced_price hq ht k L hk hL (by simp) _ (marginal_nonneg ha hp) hb

/-- In particular, the normal and tangential hypotheses are row-by-row
integral bounds. There is no assumption of a pointwise wall bound. -/
theorem PriceSafe.settle {F : ℝ} {B : ℝ → ℝ}
    (hs : PriceSafe a p F B) (ha : Positive a) (hp : 1 ≤ p)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (k : Fin n) (L : X → Point n) (C : Point n)
    (hL : ∀ᵐ x ∂μ, L x k = 1 ∧ ∀ i, L x i ∈ Ioc (0:ℝ) 1)
    (hi : ∀ i, Integrable (fun x => rowInvoice a p k F B i (L x)) μ)
    (hc : ∀ i, (∫ x, rowInvoice a p k F B i (L x) ∂μ) ≤ C i) :
    μ.real univ * (∑ i, rowMean a p i) ≤ ∑ i, C i := by
  have h : ∀ᵐ x ∂μ, (∑ i, rowMean a p i) ≤ ∑ i, rowInvoice a p k F B i (L x) := by
    filter_upwards [hL] with x hx
    rw [← sub_nonneg, ← Finset.sum_sub_distrib]
    simp_rw [rowInvoice_sub ha hp]
    exact hs k (L x) hx.1 hx.2
  have hh := integral_mono_ae (integrable_const _) (integrable_finsetSum _ (fun i _ => hi i)) h
  rw [integral_const, smul_eq_mul, integral_finsetSum _ (fun i _ => hi i)] at hh
  exact hh.trans (Finset.sum_le_sum fun i _ => hc i)

open JointEntropy.Five

/-- The deleted coordinate is the actual chosen face normal. -/
def fiveFlow (a : Table 5) (p : ℝ) (k : Fin 5) : Flow :=
  fun i j => marginal a p ((finSuccEquiv' k).symm i) ((finSuccEquiv' k).symm j)

theorem five_circulation {a : Table 5} (hb : InBalance a p) (ha : Positive a) (hp : 1 ≤ p)
    (k : Fin 5) : Circulation (fiveFlow a p k) := by
  let e : Node ≃ Fin 5 := (finSuccEquiv' k).symm
  refine ⟨fun i j => marginal_nonneg ha hp _ _, ?_, ?_⟩
  · intro i
    simp [fiveFlow, marginal]
  · intro i
    exact (e.sum_comp (marginal a p (e i))).trans
      ((hb (e i)).trans (e.sum_comp (fun j => marginal a p j (e i))).symm)

theorem five_transfer_at_face {a : Table 5} (hb : InBalance a p) (ha : Positive a)
    (hp : 1 ≤ p) (k : Fin 5) :
    let q := fiveFlow a p k
    Pack q 0 ∨ ∃ (e : Order4) (π : Routing) (U : ℝ), 0 < U ∧
      IsLeast {u | Pack q u} U ∧ Couples e q π ∧
      q = standard e (back e q) (jump e q) π + U • circuit e ∧
      ∀ i, U ≤ forward e q i ∧ forward e q i = U +
        (back e q (i+1) + jump e q (i+1) + jump e q (i+2) + load π i) :=
  fixed_normal_transfer (five_circulation hb ha hp k)

end Teichmuller

