import JointEntropy.PentCapacityGrid
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
open Site
variable {d m : ℕ} [NeZero m] {i j : Fin d} {T U z : ℝ}
def income (E : Set (Cell d m)) (f : Pt d → ℝ) := (m:ℝ)^d * ∫ u in region E, f u
def cap (E : Set (Cell d m)) (i j : Fin d) (T U : ℝ) :=
  income E (fun u => max (T*u i) (U*u j))
omit [NeZero m] in
theorem cap_comm (E : Set (Cell d m)) (i j : Fin d) (T U : ℝ) :
    cap E i j T U = cap E j i U T := by simp only [cap,max_comm]
theorem support (E : Set (Cell d m)) (hij : i ≠ j) (hT : 0 < T) (hU : 0 < U)
    (hz : z ∈ Icc (0:ℝ) 1) :
    rate z * T * position E i + z/3 * U * position E j ≤ cap E i j T U := by
  let f := fun u : Pt d => major z (T*u i) (U*u j)
  let g := fun u : Pt d => minor z (T*u i) (U*u j)
  have hf : IntegrableOn f (unit d) := by
    unfold f major
    apply branch
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · apply unit_integrable; fun_prop
    · apply unit_integrable; fun_prop
  have hg : IntegrableOn g (unit d) := by
    unfold g minor
    apply branch
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · apply unit_integrable; fun_prop
    · apply unit_integrable; fun_prop
  have h1 := project E i (a := rate z*T) hf (by
    intro u hu S hm hs
    simp only [f, update_self, update_of_ne hij.symm]
    exact major_line hm hs hz hT (mul_nonneg hU.le (hu j (mem_univ _)).1.le))
  have h2 := project E j (a := z/3*U) hg (by
    intro u hu S hm hs
    simp only [g, update_self, update_of_ne hij]
    exact minor_line hm hs hz hU (mul_nonneg hT.le (hu i (mem_univ _)).1.le))
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add,← integral_add (hf.mono_set (region_sub E)) (hg.mono_set (region_sub E))]
  unfold cap income
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_on ((hf.add hg).mono_set (region_sub E))
    ((unit_integrable (by fun_prop)).mono_set (region_sub E)) (region_measurable E)
    fun u hu => combine hz (mul_nonneg hT.le (region_sub E hu i (mem_univ _)).1.le)
omit [NeZero m] in
theorem pos_nn (E : Set (Cell d m)) (i : Fin d) : 0 ≤ position E i :=
  Finset.sum_nonneg fun _ _ => B_nonneg _ zero_le_one
theorem sharp (E : Set (Cell d m)) (hij : i ≠ j) (hT : 0 < T) (hU : 0 < U)
    (h : U * position E j ≤ T * position E i) :
    3*(T*position E i)^2 + (U*position E j)^2 ≤ 6*(T*position E i)*cap E i j T U := by
  let A := T*position E i
  let B := U*position E j
  have hA : 0 ≤ A := mul_nonneg hT.le (pos_nn E i)
  have hB : 0 ≤ B := mul_nonneg hU.le (pos_nn E j)
  change B ≤ A at h
  change 3*A^2+B^2 ≤ 6*A*_
  rcases hA.eq_or_lt with ha|ha
  · rw [le_antisymm h (ha ▸ hB),← ha];norm_num
  have hz : B/A ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one ha).mpr h⟩
  have he := support E hij hT hU hz
  rw [mul_assoc,mul_assoc (B/A/3)] at he
  change rate (B/A)*A+B/A/3*B ≤ _ at he
  unfold rate at he
  field_simp at he
  linarith only [he]
end JointEntropy.Grid.PentCapacity
