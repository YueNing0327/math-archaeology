import JointEntropy.FiveTransfer
import JointEntropy.FivePacking

noncomputable section
namespace JointEntropy.Five
open Finset Set

/-- The cost of a path from the normal through i to j and back.
All costs are net of one copy of the volume per edge. -/
def pathNet (E A H : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  E i + H j + ∑ r, if traverses i j r then A r else 0

theorem routed_sum {e : Order4} {q : Flow} {π : Routing} (hc : Couples e q π)
    {E A H : Fin 4 → ℝ} (hp : ∀ i j, 0 ≤ pathNet E A H i j) :
    0 ≤ ∑ i, (enter e q i * E i + leave e q i * H i + load π i * A i) := by
  have he : (∑ i, enter e q i * E i) = ∑ i, ∑ j, π i j * E i := by
    simp_rw [← hc.2.1, routeIn, sum_mul]
  have hh : (∑ j, leave e q j * H j) = ∑ i, ∑ j, π i j * H j := by
    simp_rw [← hc.2.2, routeOut, sum_mul]
    rw [sum_comm]
  have ha : (∑ r, load π r * A r) =
      ∑ i, ∑ j, π i j * ∑ r, if traverses i j r then A r else 0 := by
    simp_rw [load, sum_mul, mul_sum, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [sum_add_distrib, sum_add_distrib, he, hh, ha, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_nonneg fun j _ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_nonneg (hc.1 i j) (hp i j)

private theorem shift_net (f : Fin 4 → ℝ) (k : Fin 4) :
    (∑ i, f (i+k)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight k) f

/-- Price all nonexceptional portions. The jump at i uses exactly the
forward edges at i+2 and i+3; its triangle is left for the packing lemma. -/
theorem routed_rest {e : Order4} {q : Flow} {π : Routing} {U : ℝ}
    (hq : Circulation q) (hc : Couples e q π)
    (hf : ∀ i, forward e q i = U + occupied (back e q) (jump e q) π i)
    {E A H B : Fin 4 → ℝ} (hp : ∀ i j, 0 ≤ pathNet E A H i j)
    (hb : ∀ i, 0 ≤ B i + A (i+3)) :
    (∑ i, jump e q i * (A (i+2) + A (i+3))) ≤
    ∑ i, (enter e q i * E i + leave e q i * H i + back e q i * B i +
      (forward e q i - U) * A i) := by
  have pair : 0 ≤ ∑ i, back e q i * (B i + A (i+3)) :=
    sum_nonneg fun i _ => mul_nonneg (hq.nonneg _ _) (hb i)
  have h₁ := shift_net (fun i => back e q i * A (i+3)) 1
  have h₂ := shift_net (fun i => jump e q i * A (i+2)) 2
  have h₃ := shift_net (fun i => jump e q i * A (i+3)) 1
  have h13 : ∀ i : Fin 4, i+1+3 = i := by decide
  have h22 : ∀ i : Fin 4, i+2+2 = i := by decide
  simp only [h13,h22] at h₁ h₂ h₃
  have route := routed_sum hc hp
  simp only [hf, occupied, add_sub_cancel_left, add_mul, mul_add, sum_add_distrib] at pair route ⊢
  linarith only [pair,route,h₁,h₂,h₃]

/-- A four-cycle with positive unavoidable mass. M,N,K are the three
primary projections in forward, jump and reverse order. X is indexed by
target, D and Y by source. L is the actual left-endpoint contribution. -/
theorem positive_ledger {α : Type*} {e : Order4} {q : Flow} {π : Routing} {U V γ : ℝ}
    {w : Fin 4 → Walls α} {b : Fin 4 → α}
    {E H M N K X D Y L coeff qhat : Fin 4 → ℝ}
    (hq : Circulation q) (hc : Couples e q π)
    (hf : ∀ i, forward e q i = U + occupied (back e q) (jump e q) π i)
    (hu : ∀ i, (w i).U = U) (hw : ∀ i, (w i).Q = forward e q i)
    (hj : ∀ i, (w i).J = jump e q i) (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hr : ∀ i, RowTests (w i) γ (coeff i) (qhat i))
    (hproj : Projection ((∑ i, M i) - 4*V) (fun i => (w i).C (b i)) X)
    (hd : ∀ i, 0 ≤ D i)
    (ht : ∀ i, 3*V + 1.032 * (D i + X (i+3) + X i) ≤
      N i + (w i).D (b i) + (M (i+2) + (w (i+2)).C (b (i+2))) +
        (M (i+3) + (w (i+3)).C (b (i+3))))
    (hl : ∀ i m, m ∈ Icc (0:ℝ) 1 →
      m * (w i).Z (b i) + coeff i / γ * dualGain γ m * X i ≤ L i)
    (hp : ∀ i j, 0 ≤ pathNet E (fun r => M r + (w r).C (b r) - X (r+1) - V) H i j)
    (hb : ∀ i, 0 ≤ K i - Y i - V + (M (i+3) + (w (i+3)).C (b (i+3)) - X i - V)) :
    0 ≤ ∑ i, (enter e q i * E i + leave e q i * H i + back e q i * (K i - Y i - V) +
      jump e q i * (N i - D i - V) + forward e q i * (M i - V) - qhat i * X (i+1) + L i) := by
  have h31 : ∀ i : Fin 4, i+3+1 = i := by decide
  have h21 : ∀ i : Fin 4, i+2+1 = i+3 := by decide
  have rest := routed_rest (B := fun i => K i - Y i - V) hq hc hf hp (by simpa only [h31] using hb)
  have pack := pack_actual hγ hu hr hproj hd ht hl
  have pos := (w 0).Upos.trans_eq (hu 0)
  have price (i : Fin 4) := forwardNeed_charge (Q := forward e q i) (M := M i)
    (qhat := qhat i) pos (hproj.angles (i+1))
  have pay := sum_le_sum (s := univ) (fun i _ => price i)
  have shift := shift_net (fun i => forwardNeed (forward e q (i-1)) U (qhat (i-1)) * X i) 1
  simp only [add_sub_cancel_right] at shift
  simp only [hw, hj, ← shift] at pack
  have hv : (∑ _ : Fin 4, U*V) = 4*(U*V) := by simp
  simp only [h31,h21, mul_sub, sub_mul, mul_add, sum_sub_distrib,
    sum_add_distrib, mul_sum, hv] at pack rest pay ⊢
  have triple : (∑ i, jump e q i * (3*V)) = 3 * ∑ i, jump e q i * V := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [pack,rest,pay,triple]


end JointEntropy.Five
