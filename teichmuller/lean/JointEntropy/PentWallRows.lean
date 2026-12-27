import JointEntropy.PentWallRowsBill
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Five Teichmuller
open PentProjection (primary secondary M C X primary_side secondary_side charge_side charge_nonneg)
variable {m : ℕ} {a : Table 5} {p U K : ℝ} {r : Pt 4}
variable [NeZero m]
def fourRows (ha : Positive a) (hp : p ∈ Ioc (1:ℝ) 9.411) (hn : Normal p) (hr : ∀ i, 0 < r i)
    (k : Fin 5) (A : Set (Cell 4 m)) (e : Order4) (hU : 0 < U)
    (hf : ∀ i, U ≤ forward e (flow a p k r) i) (hK : reserve p A ≤ K)
    (hP : projection p A e) (hT : TestRows m a p k r e U) :
    FourRows (Set (Cell 3 m)) (flow a p k r) e U (Quart.V A) (gamma p)
      (fun _ => -K) (fun _ => K) (fun i => r i * PentFace.residual a p k A i) := by
  let w := cycleWall (m := m) ha hp.1 hr k e hU hf
  let E := fun i => second A (e i)
  have hc (i) : (w i).C (E i) = C A e i := by
    have he := secondary_side A (e i) (next e i)
    rw [next_eq] at he
    exact he.symm
  have hd (i) : (w i).D (E i) = secondary A (e i) (e (i+2)) := by
    have he := secondary_side A (e i) (skip e i)
    rw [skip_eq] at he
    exact he.symm
  refine {
    walls := w
    base := E
    M := M A e
    J := fun i => primary A (e i) (e (i+2))
    K := fun i => primary A (e i) (e (i+3))
    X := X p A e
    D := fun i => PentProjection.charge p A (e i) (e (i+2))
    Y := fun i => PentProjection.charge p A (e i) (e (i+3))
    L := fun i => balance a p k r A (e i)
    coeff := fun i => r (e i)*selfScale a k (e i) p
    qhat := fun i => r (e i)*hat a p k (e i) (next e i)
    mass := fun i => rfl
    front := ?_
    jumpEq := ?_
    tests := hT ha hp.1 hr hU hf
    proj := ?_
    angle := fun i => charge_nonneg hp.1 A _ _
    triangle := ?_
    left := ?_
    path := ?_
    pair := ?_
    row := cyclic_row ha hp.1 hn hr k A e }
  · intro i
    change r (e i)*marginal a p (axis k (e i)) (Grid.side k (e i) (next e i)) = _
    rw [Grid.side,next_eq]; rfl
  · intro i
    change r (e i)*marginal a p (axis k (e i)) (Grid.side k (e i) (skip e i)) = _
    rw [Grid.side,skip_eq]; rfl
  · simp only [hc]; exact hP
  · intro i
    rw [hd,hc,hc]
    exact PentProjection.jump_triangle hp A e i
  · intro i v hv
    have he : (e (i-1)).succAbove (next e (i-1)) = e i := by rw [next_eq,sub_add_cancel]
    have hx := charge_side p A (e (i-1)) (next e (i-1))
    rw [he] at hx
    rw [X,hx]
    exact real_weighted ha hp.1 hv (hr (e i)).le k _ _ _ he A
  · intro i j
    simp only [hc]
    exact path_free p A e hK i j
  · intro i
    have h := pair_free hp.1 A (e.injective.ne (show i+3 ≠ i by fin_cases i <;> decide))
    rw [hc,M,C,X,show i+3+1 = i by fin_cases i <;> decide,show i-1 = i+3 by fin_cases i <;> decide]
    linarith only [h]

theorem four_rows_ready (ha : Positive a) (hp : p ∈ Ioc (1:ℝ) 9.411) (hr : ∀ i, 0 < r i)
    (k : Fin 5) (A : Set (Cell 4 m)) (e : Order4) (hU : 0 < U)
    (hf : ∀ i, U ≤ forward e (flow a p k r) i) (hK : reserve p A ≤ K)
    (hP : projection p A e) (hT : TestRows m a p k r e U) :
    Nonempty (FourRows (Set (Cell 3 m)) (flow a p k r) e U (Quart.V A) (gamma p)
      (fun _ => -K) (fun _ => K) (fun i => r i * PentFace.residual a p k A i)) :=
  ⟨fourRows ha hp (normal_proof hp.1) hr k A e hU hf hK hP hT⟩
end JointEntropy.Grid.PentWall
