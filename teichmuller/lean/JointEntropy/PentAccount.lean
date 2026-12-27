import JointEntropy.PentClear

noncomputable section
namespace JointEntropy.Five
open Finset Set

theorem ShortPrices.route {A : Costs} {N H : Fin 4 → ℝ} (s : ShortPrices A N H)
    (e : Order4) (i j : Fin 4) :
    0 ≤ pathNet (fun r => -N (e r)) (fun r => A (e r) (e (r+1))) (fun r => H (e r)) i j := by
  have rot := Equiv.sum_comp (Equiv.addLeft i) (fun r =>
    if traverses i j r then A (e r) (e (r+1)) else 0)
  rw [pathNet, ← rot, Fin.sum_univ_four]
  have eq : j = i + (j-i) := by abel
  generalize hd : j-i = d at eq
  subst j
  simp only [Equiv.coe_addLeft, traverses, add_sub_cancel_left, add_zero, sub_self,
    show i+1+1 = i+2 by rw [add_assoc]; rfl, show i+2+1 = i+3 by rw [add_assoc]; rfl]
  fin_cases d <;> norm_num
  · linarith only [s.path (e i) (e i) (e i) (e i),s.diag (e i)]
  · linarith only [s.path (e i) (e (i+1)) (e (i+1)) (e (i+1)),s.diag (e (i+1))]
  · linarith only [s.path (e i) (e (i+1)) (e (i+2)) (e (i+2)),s.diag (e (i+2))]
  · linarith only [s.path (e i) (e (i+1)) (e (i+2)) (e (i+3))]

def residualBill (q : Flow) (N H R : Fin 4 → ℝ) :=
  ∑ i, (q none (some i) * (-N i) + q (some i) none * H i + R i)

theorem short_bill {q : Flow} (hp : Pack q 0) {A : Costs} {N H R : Fin 4 → ℝ}
    (hs : ShortPrices A N H) (hr : ∀ i, ∑ j, q (some i) (some j) * A i j ≤ R i) :
    0 ≤ residualBill q N H R := by
  have h := zero_paid hp hs
  simp only [totalNet,Fintype.sum_option,bill,mul_zero,zero_add,sum_add_distrib] at h
  rw [residualBill,sum_add_distrib,sum_add_distrib]
  linarith only [h,sum_le_sum (s := univ) (fun i _ => hr i)]

/-- The local estimates in the cyclic ordering. All row bounds are
pointwise; there is no assumption about aggregate payment. -/
structure FourRows (α : Type) (q : Flow) (e : Order4) (U V γ : ℝ) (N H R : Fin 4 → ℝ) where
  walls : Fin 4 → Walls α
  base : Fin 4 → α
  M : Fin 4 → ℝ
  J : Fin 4 → ℝ
  K : Fin 4 → ℝ
  X : Fin 4 → ℝ
  D : Fin 4 → ℝ
  Y : Fin 4 → ℝ
  L : Fin 4 → ℝ
  coeff : Fin 4 → ℝ
  qhat : Fin 4 → ℝ
  mass : ∀ i, (walls i).U = U
  front : ∀ i, (walls i).Q = forward e q i
  jumpEq : ∀ i, (walls i).J = jump e q i
  tests : ∀ i, RowTests (walls i) γ (coeff i) (qhat i)
  proj : Projection ((∑ i, M i) - 4*V) (fun i => (walls i).C (base i)) X
  angle : ∀ i, 0 ≤ D i
  triangle : ∀ i, 3*V + 1.032 * (D i + X (i+3) + X i) ≤
      J i + (walls i).D (base i) + (M (i+2) + (walls (i+2)).C (base (i+2))) +
        (M (i+3) + (walls (i+3)).C (base (i+3)))
  left : ∀ i m, m ∈ Icc (0:ℝ) 1 →
      m * (walls i).Z (base i) + coeff i / γ * dualGain γ m * X i ≤ L i
  path : ∀ i j, 0 ≤ pathNet (fun r => -N (e r))
    (fun r => M r + (walls r).C (base r) - X (r+1) - V) (fun r => H (e r)) i j
  pair : ∀ i, 0 ≤ K i - Y i - V + (M (i+3) + (walls (i+3)).C (base (i+3)) - X i - V)
  row : ∀ i, back e q i * (K i - Y i - V) + jump e q i * (J i - D i - V) +
    forward e q i * (M i - V) - qhat i * X (i+1) + L i ≤ R (e i)

theorem account {q : Flow} {N H R : Fin 4 → ℝ} {V γ : ℝ} (hq : Circulation q)
    (hg : γ ∈ Ioc (0:ℝ) 1)
    (hs : Pack q 0 → ∃ A, ShortPrices A N H ∧ ∀ i, ∑ j, q (some i) (some j) * A i j ≤ R i)
    (hl : ∀ e π U, 0 < U → IsLeast {u | Pack q u} U → Couples e q π →
      (∀ i, U ≤ forward e q i) → ∃ α : Type, Nonempty (FourRows α q e U V γ N H R)) :
    0 ≤ residualBill q N H R := by
  rcases fixed_normal_transfer hq with hz | ⟨e,π,U,hu,hmin,hc,_,hf⟩
  · obtain ⟨A,s,h⟩ := hs hz
    exact short_bill hz s h
  obtain ⟨α,⟨t⟩⟩ := hl e π U hu hmin hc (fun i => (hf i).1)
  have h := positive_ledger hq hc (fun i => (hf i).2) t.mass t.front t.jumpEq hg t.tests
    t.proj t.angle t.triangle t.left t.path t.pair
  unfold residualBill
  rw [← Equiv.sum_comp e]
  refine h.trans (sum_le_sum fun i _ => ?_)
  simp only [enter,leave,vertex]
  linarith only [t.row i]

end JointEntropy.Five
