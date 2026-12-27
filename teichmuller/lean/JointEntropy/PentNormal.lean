import JointEntropy.PentNormalGood
import JointEntropy.SitePair
import JointEntropy.QuartPair
noncomputable section
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
variable {m : ℕ} [NeZero m]
def price (p : ℝ) (A : Set (Cell 4 m)) : Table 4 :=
  fun i => i.insertNth 0 (fun j => C p A i j - V A)
def net (p : ℝ) (A : Set (Cell 4 m)) : Table 4 :=
  fun i => i.insertNth 0 (fun j => Site.Aprice p A i j - V A)
omit [NeZero m] in
theorem price_side (p : ℝ) (A : Set (Cell 4 m)) (i : Fin 4) (j : Fin 3) :
    price p A i (i.succAbove j) = C p A i j - V A := Fin.insertNth_apply_succAbove ..
omit [NeZero m] in
theorem net_side (p : ℝ) (A : Set (Cell 4 m)) (i : Fin 4) (j : Fin 3) :
    net p A i (i.succAbove j) = Site.Aprice p A i j - V A := Fin.insertNth_apply_succAbove ..

theorem first_pay (hp : 1 < p) (hr : RectTest 5 p) (hu : p ≤ 9.5) (I : Rows m) :
    (∑ y, premium p (I y))/(m:ℝ) ≤ Quart.cost p I - (∑ y, frac (I y))/(m:ℝ) +
      (∑ x, pay D₃ (col I x))/(m:ℝ) := by
  unfold Quart.cost
  by_cases h : 3/4 < frac (deck I) → 0.24*frac (deck I) ≤ frac (poor I)
  · have hc := third_due hp hu I
    have he := first_general hp hu hr I h
    dsimp only at he hc
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_div, mul_div_right_comm] at he
    linarith only [hc,he]
  · push Not at h
    have hc := good_due hp hu I h.1 h.2.le
    have he := good_first hp hu I h.1
    dsimp only at he hc
    linarith only [hc,he]

theorem step_links (hp : 1 < p) (hr : RectTest 5 p) (hu : p ≤ 9.5) (A : Set (Cell 4 m))
    (i : Fin 4) (j : Fin 3) :
    N p A i ≤ C p A i j - V A + pi₃ A (i.succAbove j) ∧
    pi₃ A i ≤ C p A i j - V A + pi₂ A (i.succAbove j) ∧
    pi₂ A i ≤ C p A i j - V A + pi₁ A (i.succAbove j) := by
  obtain ⟨hc,hv,hn,hi,hj⟩ := Quart.lift hp A i j D₃
  obtain ⟨hk,hl⟩ := (Quart.lift hp A i j D₂).2.2.2
  have he := (Quart.lift hp A i j D₁).2.2.2.2
  rw [hc,hv,hn,pi₃,pi₂,pi₁,hi,hj,hk,hl,he]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact ⟨Finset.sum_le_sum (fun x _ => first_pay hp hr hu (matrix A i j x)),
    Finset.sum_le_sum (fun x _ => (middle_pay hp hu (matrix A i j x)).1),
    Finset.sum_le_sum (fun x _ => (middle_pay hp hu (matrix A i j x)).2)⟩

theorem normal_two (hp : 1 < p) (hu : p ≤ 9.5) (A : Set (Cell 4 m)) (i : Fin 4) :
    N p A i ≤ pi₂ A i := by
  rw [N,charge_slices,pi₂,pi₀_slices]
  refine Finset.sum_le_sum fun y _ => (premium_le_kernel hp _).trans ?_
  generalize slices A i y = X
  rcases (frac_mem X).1.eq_or_lt with h|h
  · simp [← h,kernel]
  · simpa [show D₂ 1 = 0 by norm_num [D₂]] using angle2 hp hu (L := 1)
      (by norm_num) (show frac X ∈ Ioc (0:ℝ) 1 from ⟨h,(frac_mem _).2⟩)

end JointEntropy.Grid.Pent
