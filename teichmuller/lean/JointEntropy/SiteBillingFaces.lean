import JointEntropy.SiteBillingAxes

/-! Deleting face l leaves invoice k at the unique slot mapped to it by
l.succAbove. All coefficient labels remain in ambient coordinates. -/

noncomputable section
namespace JointEntropy.Grid.Site
open Ramp Set Function
open scoped Classical

variable {d m : ℕ}

def slot (l k : Fin (d+1)) (h : l ≠ k) : Fin d :=
  (Fin.exists_succAbove_eq h.symm).choose

theorem slot_eq (l k : Fin (d+1)) (h : l ≠ k) :
    l.succAbove (slot l k h) = k := (Fin.exists_succAbove_eq h.symm).choose_spec

theorem tax_insert (p : ℝ) (f : Fibres (d+1) m) (l : Fin (d+1)) (i : Fin m)
    (j : Fin d) (x : Cell d m) (t : ℝ) :
    tax p f (l.succAbove j) (l.insertNth i x) t = tax p (border f l i) j x t := by
  have he (a : Fin m) : line (sectionAt f a) (l.succAbove j) (l.insertNth i x) =
      line (sectionAt (border f l i) a) j x := by
    ext b
    simp only [line, sectionAt, border, mem_ofPred_eq, Fin.insertNth_update]
  simp only [tax, he]

theorem other_cost (p : ℝ) (f : Fibres (d+1) m) (l k : Fin (d+1)) (i : Fin m) (t : ℝ) :
    otherAxes k l i t (fun x => tax p f k x t) =
      if h : l ≠ k then lossCost p (border f l i) (slot l k h) t else 0 := by
  by_cases h : l = k
  · subst l
    simp
  rw [dite_eq_left h, otherAxes, dite_eq_right h]
  have he (x : Cell d m) :
      tax p f k (l.insertNth i x) t = tax p (border f l i) (slot l k h) x t := by
    simpa only [slot_eq] using tax_insert p f l i (slot l k h) x t
  simp only [he, lossCost, slot]

private theorem axes_mul (k : Fin d) (t a : ℝ) (P : Cell d m → ℝ) :
    axes k t (fun x => a*P x) = a*axes k t P := by
  rw [axes, axes, mul_left_comm a]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cost_faces (p : ℝ) (f : Fibres (d+1) m) (q : Pt (d+1)) (i : Fin m) (t : ℝ) :
    (∑ k, q k * ∑ l, otherAxes k l i t (fun x => tax p f k x t)) =
      ∑ l, ∑ j : Fin d, q (l.succAbove j)*lossCost p (border f l i) j t := by
  have he (k l : Fin (d+1)) :
      q k * otherAxes k l i t (fun x => tax p f k x t) =
        otherAxes k l i t (fun x => q k * tax p f k x t) := by
    unfold otherAxes
    split
    · exact mul_zero _
    exact (axes_mul _ _ _ _).symm
  simp only [Finset.mul_sum, he]
  rw [sum_otherAxes i t (fun k x => q k*tax p f k x t)]
  simp only [tax_insert, axes_mul, lossCost]

end JointEntropy.Grid.Site
