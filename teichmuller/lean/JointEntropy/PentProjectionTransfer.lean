import JointEntropy.PentProjectionColumn
import JointEntropy.PentProjectionMeas

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Function
open scoped Classical
variable {d n : ℕ}

def internal (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :=
  Real.log (frac (rangeAt A i j a) / frac (line A j a))
def external (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :=
  Real.log (rank (rangeAt A i j a) (a j) / frac (rangeAt A i j a))
def tariff (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :=
  0.4*internal A i j a + external A i j a
def reserve (A : Set (Cell n m)) (i j : Fin n) := weightSum (tariff A i j) A / m

theorem positive_line {A : Set (Cell n m)} {a : Cell n m} (ha : a ∈ A) (i : Fin n) :
    0 < frac (line A i a) := by
  have hi : a i ∈ line A i a := by simpa [line] using ha
  exact div_pos (Nat.cast_pos.mpr ((ncard_pos (line A i a).toFinite).mpr ⟨_,hi⟩))
    (Nat.cast_pos.mpr (Nat.zero_lt_of_lt (a i).isLt))

theorem line_sub (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :
    line A j a ⊆ rangeAt A i j a := fun _ ht => positive_line (A := A) (a := update a j _) ht i

theorem cell_transfer (hp : p ∈ Ioc (1:ℝ) 9.411) (hx : 0 < x)
    (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :
    0.118 * Site.scaled p (line A j a) x ≤
      (∑ z, A.indicator (tariff A i j) (update a j z)) / m := by
  refine (scaled_column hp hx (line_sub A i j a)).trans_eq ?_
  have h (z : Fin m) : rangeAt A i j (update a j z) = rangeAt A i j a := by
    ext t
    simp [rangeAt]
  have he (z : Fin m) : A.indicator (tariff A i j) (update a j z) =
      (line A j a).indicator (fun z => 0.4*Real.log (frac (rangeAt A i j a) / frac (line A j a)) +
        Real.log (rank (rangeAt A i j a) z / frac (rangeAt A i j a))) z := by
    simp only [indicator_apply,tariff,internal,external,h,line_update,update_self]
    rfl
  simp_rw [he]
  rw [← Finset.sum_indicator_subset _ (Finset.subset_univ (line A j a).toFinset), Set.coe_toFinset]

theorem angular_sum (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (l : Fin d) :
    Site.angular p A i l =
      ∑ a, ∫ x in segment (a i), Site.scaled p (line A (i.succAbove l) a) x := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) i)
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
  have he : line A (i.succAbove l) (i.insertNth r a) =
      line (sectionAt (slices A i) r) l a := by
    ext s
    simp only [line,← Fin.insertNth_update,sectionAt,slices,mem_ofPred_eq]
  change _ = ∫ x in segment ((i.insertNth r a : Cell (d+1) m) i),
    Site.scaled p (line A (i.succAbove l) (i.insertNth r a)) x
  rw [Fin.insertNth_apply_same,he,Ramp.span,inter_eq_self_of_subset_left (segment_sub r)]

theorem transfer [NeZero m] (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Cell (d+1) m))
    {i j : Fin (d+1)} {l : Fin d} (hl : i.succAbove l = j) :
    0.118 * Site.angular p A i l ≤ reserve A i j := by
  rw [angular_sum,hl,Finset.mul_sum]
  have h (a : Cell (d+1) m) :
      0.118 * (∫ x in segment (a i), Site.scaled p (line A j a) x) ≤
      (1/(m:ℝ))*((∑ z, A.indicator (tariff A i j) (update a j z))/m) := by
    have hi : IntegrableOn (Site.scaled p (line A j a)) (segment (a i)) :=
      ((Site.scaled_cont hp.1 (line A j a)).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
      ((segment_sub (a i)).trans Ioo_subset_Icc_self)
    rw [← integral_const_mul,← segment_length (a i),← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on (hi.const_mul _) (integrableOn_const measure_Ioo_lt_top.ne)
      (segment_measurable _) fun _ hx => cell_transfer hp (segment_sub _ hx).1 A i j a
  refine (Finset.sum_le_sum fun a _ => h a).trans_eq ?_
  rw [← Finset.mul_sum,← Finset.sum_div,sum_update,reserve,weightSum]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp

theorem transfer_discount [NeZero m] (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Cell (d+1) m))
    {i j : Fin (d+1)} {l : Fin d} (hl : i.succAbove l = j) :
    0.118 * angular p A i l ≤ reserve A i j :=
  (mul_le_mul_of_nonneg_left (angular_le hp.1 _ _ _) (by norm_num)).trans (transfer hp A hl)

end JointEntropy.Grid.PentProjection
