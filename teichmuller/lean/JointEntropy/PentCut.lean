import JointEntropy.PentAccount
import JointEntropy.QuartFinish
import JointEntropy.FlowSettlement

noncomputable section
open MeasureTheory Set Teichmuller JointEntropy.Five
namespace JointEntropy.Grid.PentFace
open Quart
variable {m : ℕ} [NeZero m] {a : Table 5} {p : ℝ}

def residual (a : Table 5) (p : ℝ) (k : Fin 5) (A : Set (Cell 4 m)) (i : Fin 4) :=
  (m:ℝ)^3 * gridCost (tangentFee a p k i) i A -
    V A*rowMean a p (axis k i) - marginal a p (axis k i) k*(V A+pi₁ A i)

theorem settle (ha : Positive a) (hp : 1 < p) (hb : InBalance a p) (k : Fin 5)
    (A : Set (Cell 4 m))
    (h : 0 ≤ residualBill (fiveFlow a p k) (N p A) (pi₁ A) (residual a p k A)) :
    (∫ y in region A, (∑ i, rowMean a p i) - normalFee a p k y) ≤
      ∑ i, gridCost (tangentFee a p k i) i A := by
  have hx : (∑ i, marginal a p k (axis k i)) = ∑ i, marginal a p (axis k i) k := by
    have h₀ := hb k
    rw [Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove _ k] at h₀
    exact add_left_cancel h₀
  have cost := normal ha hp k A
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hv : (m:ℝ)^3 * volume.real (region A) = V A := by
    rw [region_volume,V,seats_card]
    field_simp
  have hf : volume (region A) ≠ ⊤ := measure_ne_top_of_subset (region_sub A)
    (by rw [unit_volume];simp)
  apply le_of_mul_le_mul_left _ (pow_pos hm 3)
  rw [integral_sub (integrableOn_const hf)
    ((unit_integrable (normalFee_continuous ha hp k)).mono_set (region_sub A)),
    setIntegral_const,smul_eq_mul,mul_sub,← mul_assoc,hv,
    Fin.sum_univ_succAbove (rowMean a p) k,rowMean_eq ha hp.le,
    Fin.sum_univ_succAbove (marginal a p k) k,
    show marginal a p k k = 0 by simp [marginal]]
  change 0 ≤ ∑ i, (marginal a p k (axis k i) * (-N p A i) +
    marginal a p (axis k i) k * pi₁ A i + residual a p k A i) at h
  simp only [residual,axis,mul_add,mul_neg,Finset.sum_neg_distrib,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at cost hx h ⊢
  linarith only [cost,h,congrArg (fun z => V A*z) hx]

def ClearRows (p : ℝ) : Prop :=
  ∀ {m : ℕ}, [NeZero m] → ∀ {a : Table 5}, Positive a → InBalance a p →
    ∀ (k : Fin 5) (A : Set (Cell 4 m)), Pack (fiveFlow a p k) 0 →
    ∃ B, ShortPrices B (N p A) (pi₁ A) ∧ ∀ i,
      ∑ j, fiveFlow a p k (some i) (some j) * B i j ≤ residual a p k A i

def ForcedRows (p : ℝ) : Prop :=
  ∀ {m : ℕ}, [NeZero m] → ∀ {a : Table 5}, Positive a → InBalance a p →
    ∀ (k : Fin 5) (A : Set (Cell 4 m)) (e : Order4) (π : Routing) (U : ℝ),
    0 < U → IsLeast {u | Pack (fiveFlow a p k) u} U → Couples e (fiveFlow a p k) π →
    (∀ i, U ≤ forward e (fiveFlow a p k) i) → ∃ α : Type,
      Nonempty (FourRows α (fiveFlow a p k) e U (V A) (1-1/p)
        (N p A) (pi₁ A) (residual a p k A))

end JointEntropy.Grid.PentFace

namespace Teichmuller
open JointEntropy.Grid PentFace

theorem five_of_rows (hs : ClearRows (R 5)) (hf : ForcedRows (R 5)) : BoxWins 5 (R 5) := by
  have hp : 1 < R 5 := by linarith only [(rect_bounds (show 3 ≤ 5 by decide)).1]
  have hg : 1-1/R 5 ∈ Ioc (0:ℝ) 1 := by
    have h : 0 < R 5 := zero_lt_one.trans hp
    exact ⟨sub_pos.mpr ((div_lt_one h).mpr hp), sub_le_self _ (by positivity)⟩
  apply boxWins_of_cuts (d := 4) hp
  intro a ha hb k m hm A
  exact settle ha hp hb k A (account (five_circulation hb ha hp.le k) hg
    (hs ha hb k A) (hf ha hb k A))

theorem all_of_five_rows (hs : ClearRows (R 5)) (hf : ForcedRows (R 5)) : AllDimensions :=
  all_iff_five.mpr (five_of_rows hs hf)

end Teichmuller
