import JointEntropy.PentCapacityLine
noncomputable section
open MeasureTheory Set Function
open scoped Classical
namespace JointEntropy.Grid.PentCapacity
variable {S : Set ℝ} {z T x y : ℝ}
def major (z x y : ℝ) := if z*x ≤ y then max x y - 2*z/3*y else 2*rate z*x
def minor (z x y : ℝ) := if y ≤ z*x then z/3*(z*x) else 2*z/3*y
theorem combine (hz : z ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    major z x y + minor z x y ≤ max x y := by
  unfold major minor rate
  have hl := mul_le_of_le_one_left hx hz.2
  split_ifs with h k k
  · rw [le_antisymm k h]; nlinarith only [mul_nonneg (sq_nonneg z) hx]
  · linarith
  · rw [max_eq_left (k.trans hl)]; linarith
  · exact (k (le_of_not_ge h)).elim
theorem branch {α : Type} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    {P : α → Prop} [DecidablePred P] (h : MeasurableSet {x | P x}) (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => if P x then f x else g x) μ := by
  refine ((hf.indicator h).add (hg.indicator h.compl)).congr (.of_forall fun x => ?_)
  by_cases hx : P x <;> simp [hx]
theorem major_line (hm : MeasurableSet S) (hs : S ⊆ Ioo (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hT : 0 < T) (hy : 0 ≤ y) :
    rate z * T * lineB S ≤ ∫ x in S, major z (T*x) y := by
  have hi : IntegrableOn (fun x => major z (T*x) y) S := by
    unfold major
    apply branch
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact (((lint hs).const_mul T).sup (cint hs y)).sub (cint hs _)
    · exact ((lint hs).const_mul T).const_mul _
  rcases hz.1.eq_or_lt with he|hz0
  · subst z
    have h1 := floorMoment hm hs (t := 0) (fun _ hx => (hs hx).1.le)
    have h2 : (∫ x in S, T*x) ≤ ∫ x in S, major 0 (T*x) y := by
      refine setIntegral_mono_on ((lint hs).const_mul _) hi hm (fun x _ => ?_)
      simpa only [major,zero_mul,ite_eq_left hy,mul_zero,zero_div,sub_zero] using le_max_left (T*x) y
    rw [integral_const_mul] at h2
    unfold lineB rate
    linarith only [h2,mul_le_mul_of_nonneg_left h1 hT.le]
  let t := y/(z*T)
  have ht : 0 ≤ t := by unfold t; positivity
  have he : y = z*T*t := (mul_div_cancel₀ y (by positivity : z*T ≠ 0)).symm
  refine extend hm hs ht (mul_nonneg (rate_bounds hz).1 hT.le) hi ?_ ?_
  · intro U hU hu hh
    have hf : EqOn (fun x => major z (T*x) y)
        (fun x => T*(max x (z*t)-2*z/3*(z*t))) U := by
      intro x hx
      have h : z*(T*x) ≤ y := by rw [← mul_assoc,he]; exact mul_le_mul_of_nonneg_left (hh _ hx) (by positivity)
      dsimp only
      rw [major,ite_eq_left h,mul_sub,mul_max_of_nonneg _ _ hT.le,show T*(z*t) = y by rw [he]; ring,he]
      ring
    rw [setIntegral_congr_fun hU hf,integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (short hU hu hz ht hh) hT.le]
  · intro x hx
    have h : y < z*(T*x) := by rw [← mul_assoc,he]; exact mul_lt_mul_of_pos_left hx (by positivity)
    rw [major,ite_eq_right h.not_ge]; ring
theorem minor_line (hm : MeasurableSet S) (hs : S ⊆ Ioo (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hT : 0 < T) (hx : 0 ≤ x) :
    z/3 * T * lineB S ≤ ∫ y in S, minor z x (T*y) := by
  have hz0 := hz.1
  have hi : IntegrableOn (fun y => minor z x (T*y)) S := by
    unfold minor
    apply branch
    · exact measurableSet_le (by fun_prop) measurable_const
    · exact cint hs _
    · exact ((lint hs).const_mul T).const_mul _
  let t := z*x/T
  have ht : 0 ≤ t := by unfold t; positivity
  refine extend hm hs ht (by positivity) hi ?_ ?_
  · intro U hU hu hh
    have hf : EqOn (fun y => minor z x (T*y)) (fun _ => z/3*(z*x)) U := by
      intro y hy
      dsimp only
      rw [minor,ite_eq_left ((le_div_iff₀' hT).mp (hh _ hy))]
    rw [setIntegral_congr_fun hU hf,setIntegral_const,smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left (ceilMoment hU hu hh) (by positivity : 0 ≤ z/3*T)
    unfold t at h
    convert h using 1
    field_simp
  · intro y hy
    rw [minor,ite_eq_right ((div_lt_iff₀' hT).mp hy).not_ge]; ring
end JointEntropy.Grid.PentCapacity
