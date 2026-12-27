import JointEntropy.PentCapacityDual
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
open Site
variable {d m : ℕ} [NeZero m] {i j : Fin d} {T U r : ℝ}
private theorem flip {A B r C : ℝ} (hA : 0 < A) (h : B ≤ A)
    (hr : r ∈ Ioc (0:ℝ) 1) (h1 : r*A ≤ B → 3*B^2 + (r*A)^2 ≤ 6*B*C)
    (h2 : B ≤ r*A → 3*(r*A)^2+B^2 ≤ 6*(r*A)*C) :
    3*r*A^2 + (3-3*r+r^2)*B^2 ≤ 6*A*C := by
  rcases le_total (r*A) B with h3|h3
  · have h4 := mul_le_mul_of_nonneg_left (h1 h3) hA.le
    have h5 := mul_nonneg (sub_nonneg.mpr h) (add_nonneg
      (sq_nonneg (2*r*(A-B)-3*(1-r)*B)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg ((1-r)*B))))
    apply le_of_mul_le_mul_left _ ((mul_pos hr.1 hA).trans_le h3)
    linarith only [h4,h5]
  have h4 := mul_nonneg (pow_nonneg (sub_nonneg.mpr hr.2) 3) (sq_nonneg B)
  apply le_of_mul_le_mul_left _ hr.1
  linarith only [h2 h3,h4]
theorem pair (E : Set (Cell d m)) (hij : i ≠ j) (hT : 0 < T) (hU : 0 < U)
    (hr : r ∈ Ioc (0:ℝ) 1) (hA : 0 < T*position E i) (h : U*position E j ≤ T*position E i) :
    3*(1+r)*(T*position E i)^2+(3-3*r+2*r^2)*(U*position E j)^2 ≤
      6*(T*position E i)*(cap E i j T (r*U) + cap E i j (r*T) U) := by
  have hB := mul_nonneg hU.le (pos_nn E j)
  have h1 := sharp E hij hT (mul_pos hr.1 hU)
    (show r*U*position E j ≤ T*position E i by rw [mul_assoc];exact (mul_le_of_le_one_left hB hr.2).trans h)
  have h2 := flip (C := cap E i j (r*T) U) hA h hr (by
    rw [cap_comm, ← mul_assoc r T]; exact sharp E hij.symm hU (mul_pos hr.1 hT)) (by
    rw [← mul_assoc r T]; exact sharp E hij (mul_pos hr.1 hT) hU)
  linarith only [h1,h2]
def blend (E : Set (Cell d m)) (i j : Fin d) (T U : ℝ) :=
  36/175 * (cap E i j T (0.75*U) + cap E i j (0.75*T) U) +
  64/193 * (cap E i j T (0.93*U) + cap E i j (0.93*T) U)
omit [NeZero m] in
theorem blend_eq (E : Set (Cell d m)) (i j : Fin d) (T U : ℝ) :
    blend E i j T U = income E (fun u => mix (T*u i) (U*u j)) := by
  have hi (a b : ℝ) : IntegrableOn (fun u => max (a*u i) (b*u j)) (region E) :=
    (unit_integrable (by fun_prop)).mono_set (region_sub E)
  have hj (r w : ℝ) : IntegrableOn (fun u => w*(max (T*u i) (r*U*u j) + max (r*T*u i) (U*u j))) (region E) :=
    ((hi _ _).add (hi _ _)).const_mul _
  unfold blend cap income mix
  simp only [← mul_assoc]
  rw [integral_add (hj _ _) (hj _ _),
    integral_const_mul,integral_const_mul,integral_add (hi _ _) (hi _ _),integral_add (hi _ _) (hi _ _)]
  ring
theorem blend_lower (E : Set (Cell d m)) (hij : i ≠ j) (hT : 0 < T) (hU : 0 < U)
    (hA : 0 < T*position E i) (h : U*position E j ≤ T*position E i) :
    2.92*(T*position E i)^2+(U*position E j)^2 ≤
      5.84*(T*position E i)*blend E i j T U := by
  have h1 := pair E hij hT hU (r := 0.75) (by norm_num) hA h
  have h2 := pair E hij hT hU (r := 0.93) (by norm_num) hA h
  unfold blend
  linarith only [h1,h2,sq_nonneg (U*position E j)]
end JointEntropy.Grid.PentCapacity
