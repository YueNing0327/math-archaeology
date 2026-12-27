import JointEntropy.NineDual
import JointEntropy.NineRate
import JointEntropy.Cycles
import JointEntropy.FlowSettlement

/-! nine-normal.md §2: compare a single affine support at the actual
maximizer. The onset is the exact dual threshold, not the upper
endpoint of its certified interval. -/

namespace JointEntropy.Nine
open Set Teichmuller
variable {q a : ℝ}

/-- The cost comparison also holds at a = 0 without a limit passage. -/
theorem dual_cost_le (hq : admissible q) (ha : a ∈ Icc 0 q) :
    C a ≤ a*T q + E a := by
  rcases ha.1.eq_or_lt with h | h
  · simp [← h, C, E]
  have ht := T_mono ⟨h, ha.2.trans hq.2⟩ ⟨h.trans_le ha.2, hq.2⟩ ha.2
  rw [T, div_le_iff₀ h] at ht
  linarith only [ht]

theorem B_cycle (hq : admissible q) (t : ℝ) :
    B q t ≤ 7 * positivePrice 1.506 (t/7) := by
  have ha := rate_mem hq t
  have hcost := dual_cost_le hq ha
  have hap : rate q t ∈ Icc 0 ((1.506:ℝ)-1) :=
    ⟨ha.1, by linarith only [ha.2, hq.2]⟩
  unfold B
  unfold C at hcost
  linarith only [hcost, positivePrice_affine_le hap (t/7)]

theorem B_of_nonpos (hq : admissible q) {t : ℝ} (ht : t ≤ 0) : B q t = 0 := by
  refine le_antisymm ((B_cycle hq t).trans_eq ?_) (B_nonneg hq t)
  rw [positivePrice, ite_eq_left (div_nonpos_of_nonpos_of_nonneg ht (by norm_num)), mul_zero]

theorem balanced {V : Type*} [Fintype V] [DecidableEq V]
    (hq : admissible q) (k : V) (L : V → ℝ) (hk : L k = 1)
    (hL : ∀ i, L i ∈ Ioc (0:ℝ) 1) (hn : Fintype.card V ≤ 9)
    (w : V → V → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hb : ∀ i, (∑ j, w i j) = ∑ j, w j i) :
    0 ≤ ∑ i, ∑ j, w i j * cyclePrice k L 1.506 (B q) i j := by
  apply balanced_price_nonneg k L hk hL (by norm_num) (by norm_num)
    (r := 7) (by norm_num) _ (fun _ ht => B_of_nonpos hq ht)
    (fun t _ => B_cycle hq t) w hw hb
  norm_num
  exact_mod_cast hn

theorem price_safe {a : Table 9} {p : ℝ} (hq : admissible q) (ha : Positive a)
    (hp : 1 < p) (hb : InBalance a p) : PriceSafe a p 1.506 (B q) :=
  fun k L hk hL => balanced hq k L hk hL (by simp) _ (marginal_nonneg ha hp.le) hb

end JointEntropy.Nine
