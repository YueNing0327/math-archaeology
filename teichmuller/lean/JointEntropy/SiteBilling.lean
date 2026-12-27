import JointEntropy.SiteBillingFaces
import JointEntropy.SiteScale

/-! Billing the original directed kernel. The variation on the billing
axis uses the actual section; the other terms are invoices on the
entering faces. The weighted sum does not require a sign for the prices. -/

namespace JointEntropy.Grid.Site
open Ramp Set

variable {d m : ℕ} {p t : ℝ}

theorem cost_cont (hp : 1 < p) (f : Fibres d m) (k : Fin d) :
    Continuous (lossCost p f k) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ =>
    (continuous_finsetProd _ fun j _ => width_continuous (x j)).mul (tax_cont hp f k x))

theorem cost_nonneg (hp : 1 < p) (f : Fibres d m) (k : Fin d) (_ht : 0 ≤ t) :
    0 ≤ lossCost p f k t :=
  mul_nonneg (by positivity : 0 ≤ 1/(m:ℝ))
    (Finset.sum_nonneg fun x _ => mul_nonneg
      (Finset.prod_nonneg fun _ _ => width_nonneg _ _) (tax_nonneg hp f k x t))

theorem cost_zero (p : ℝ) (f : Fibres d m) (k : Fin d) : lossCost p f k 0 = 0 := by
  simp [lossCost, axes, tax_zero]

theorem cost_deriv_axes [NeZero m] (hp : 1 < p) (f : Fibres (d+1) m) (k : Fin (d+1))
    {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (lossCost p f k)
      (axes k t (fun x => scaled p (line (sectionAt f i) k x) t) +
        ∑ l, otherAxes k l i t (fun x => tax p f k x t)) t :=
  axes_rate hi k (fun x => tax_deriv hp f k x hi)

variable [NeZero m]

theorem cost_deriv (hp : 1 < p) (f : Fibres (d+1) m) (k : Fin (d+1))
    {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (lossCost p f k)
      (axes k t (fun x => scaled p (line (sectionAt f i) k x) t) +
        ∑ l ∈ Finset.univ.erase k,
          if h : l ≠ k then lossCost p (border f l i) (slot l k h) t else 0) t := by
  have hd := cost_deriv_axes hp f k hi
  rw [← Finset.sum_erase (f := fun l => otherAxes k l i t (fun x => tax p f k x t)) _
    (otherAxes_self k i t (fun x => tax p f k x t))] at hd
  simp only [other_cost] at hd
  exact hd

theorem cost_deriv_pred (hp : 1 < p) (f : Fibres (d+1) m) (k : Fin (d+1))
    {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (lossCost p f k)
      (axes k t (fun x => scaled p (line (sectionAt f i) k x) t) +
        ∑ j : Fin d, lossCost p (border f (k.succAbove j) i) (j.predAbove k) t) t := by
  have hd := cost_deriv_axes hp f k hi
  rw [Fin.sum_univ_succAbove _ k, otherAxes_self, zero_add] at hd
  have he (j : Fin d) :
      otherAxes k (k.succAbove j) i t (fun x => tax p f k x t) =
        lossCost p (border f (k.succAbove j) i) (j.predAbove k) t := by
    rw [other_cost, dite_eq_left (k.ne_succAbove j).symm]
    congr 1
    exact (k.succAbove j).succAbove_right_injective
      ((slot_eq _ _ _).trans (Fin.succAbove_succAbove_predAbove k j).symm)
  simp_rw [he] at hd
  exact hd

theorem cost_sum_deriv (hp : 1 < p) (f : Fibres (d+1) m) (q : Pt (d+1))
    {i : Fin m} (hi : t ∈ segment i) :
    HasDerivAt (fun s => ∑ k, q k*lossCost p f k s)
      ((∑ k, q k * axes k t (fun x => scaled p (line (sectionAt f i) k x) t)) +
        ∑ l, ∑ j : Fin d, q (l.succAbove j)*lossCost p (border f l i) j t) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (cost_deriv_axes hp f k hi).const_mul (q k)
  simp only [mul_add] at hd
  rw [Finset.sum_add_distrib, cost_faces] at hd
  exact hd

end JointEntropy.Grid.Site
