import JointEntropy.PentWallRowsDefs
import JointEntropy.PentNormalRoute

/-! Separate whole fractions of actual rows before routing. The zero-normal
circulation uses the original stationary marginal weights. The auxiliary
end prices are only used on edges with zero flow. -/
noncomputable section
open Set Teichmuller JointEntropy.Five
namespace JointEntropy.Grid.PentFace
open Quart
open Pent (net net_side)
variable {m : ℕ} [NeZero m] {p : ℝ} {a : Table 5}

theorem stationary_prices (hp : 1 < p) (hu : p ≤ 9.5) (A : Set (Cell 4 m)) :
    ∃ K, PentWall.reserve p A ≤ K ∧ ShortPrices (net p A) (fun _ => -K) (fun _ => K) := by
  have eq (x y : Fin 4) (u : Fin 3) (h : x.succAbove u = y) :
      net p A x y = Site.Aprice p A x u - V A := h ▸ net_side p A x u
  have pairwise (i j : Fin 4) (h : i ≠ j) : 0 ≤ net p A i j + net p A j i := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq h
    rw [net_side,eq _ _ _ ht]
    linarith only [Site.pair hp A i l t ht]
  have tri (i j r : Fin 4) (h : i ≠ j) (h' : j ≠ r) (h'' : r ≠ i) :
      0 ≤ net p A i j + net p A j r + net p A r i := by
    obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h.symm
    obtain ⟨s,hs⟩ := Fin.exists_succAbove_eq h'.symm
    obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq h''.symm
    rw [eq _ _ _ hl,eq _ _ _ hs,eq _ _ _ ht]
    have hr : p ∈ Ioc (1:ℝ) Cross.P := ⟨hp,hu.trans (by norm_num [Cross.P])⟩
    linarith only [MinAxis.cyclic hr A hl hs ht]
  let cost (x : Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
    net p A x.1 x.2.1 + net p A x.2.1 x.2.2.1 + net p A x.2.2.1 x.2.2.2
  obtain ⟨x,hx⟩ := Finite.exists_min cost
  let K := max (PentWall.reserve p A) (-(cost x)/2)
  have hd (i) : net p A i i = 0 := by simp [net]
  have hpair (i j) : 0 ≤ net p A i j + net p A j i := by
    by_cases h : i = j
    · simp [h,hd]
    exact pairwise _ _ h
  refine ⟨K,le_max_left _ _,hd,hpair,?_,?_⟩
  · intro i j k
    by_cases h : i = j
    · subst j; simpa [hd] using hpair i k
    by_cases h₁ : j = k
    · subst k; simpa [hd] using hpair i j
    by_cases h₂ : k = i
    · subst k; simpa [hd] using hpair i j
    exact tri i j k h h₁ h₂
  · intro i j k l
    have h : cost x ≤ net p A i j + net p A j k + net p A k l := hx (i,j,k,l)
    have hh : -(cost x)/2 ≤ K := le_max_right _ _
    linarith only [h,hh]

def table (a : Table 5) (p : ℝ) (k : Fin 5) : Table 4 :=
  fun i j => marginal a p (axis k i) (axis k j)

theorem circulation (ha : Positive a) (hp : 1 < p) (k : Fin 5) {r : Pt 4}
    (hr : ∀ i, 0 < r i)
    (hb : ∀ i, (∑ j, r i * table a p k i j) = ∑ j, r j * table a p k j i) :
    Circulation (PentWall.flow a p k r) := by
  constructor
  · intro i j
    cases i <;> cases j <;> first | exact le_rfl | exact mul_nonneg (hr _).le (marginal_nonneg ha hp.le _ _)
  · intro i; cases i <;> simp [PentWall.flow,marginal]
  · intro i
    cases i with
    | none => simp [PentWall.flow]
    | some i =>
      rw [Fintype.sum_option,Fintype.sum_option]
      exact congrArg (fun z : ℝ => 0 + z) (hb i)

def Internal (a : Table 5) (p : ℝ) (k : Fin 5) (A : Set (Cell 4 m)) :=
  ∀ r : Pt 4, (∀ i, 0 < r i) → ∀ K, PentWall.reserve p A ≤ K →
    ∀ e U, 0 < U → (∀ i, U ≤ forward e (PentWall.flow a p k r) i) →
    ∃ α : Type, Nonempty (FourRows α (PentWall.flow a p k r) e U (V A) (gamma p)
      (fun _ => -K) (fun _ => K) (fun i => r i * residual a p k A i))

theorem stationary_pay (ha : Positive a) (hp : 1 < p) (hu : p ≤ 9.5) (k : Fin 5)
    (A : Set (Cell 4 m)) (h : Internal a p k A)
    (hn : ∀ i, (∑ j, table a p k i j * net p A i j) ≤ residual a p k A i)
    {r : Pt 4} (hr : ∀ i, 0 < r i)
    (hb : ∀ i, (∑ j, r i * table a p k i j) = ∑ j, r j * table a p k j i) :
    0 ≤ ∑ i, r i * residual a p k A i := by
  obtain ⟨K,hK,hs⟩ := stationary_prices hp hu A
  have hg : gamma p ∈ Ioc (0:ℝ) 1 := ⟨gamma_pos hp, sub_le_self _ (div_nonneg zero_le_one (zero_le_one.trans hp.le))⟩
  have hz (i) : (∑ j, PentWall.flow a p k r (some i) (some j) * net p A i j) ≤
      r i * residual a p k A i := by
    simpa only [PentWall.flow,table,Finset.mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (hn i) (hr i).le
  have bill := account (circulation ha hp k hr hb) hg (fun _ => ⟨_,hs,hz⟩)
    (fun e _ U hU _ _ hf => h r hr K hK e U hU hf)
  simpa only [residualBill,PentWall.flow,zero_mul,zero_add] using bill

end JointEntropy.Grid.PentFace
