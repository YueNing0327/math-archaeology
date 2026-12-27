import JointEntropy.PentProjectionPlane

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Function
open scoped Classical
variable {n d : ℕ} [NeZero m]

theorem collect_second (A : Set (Cell (d+1) m)) (i j : Fin (d+1)) (r : Fin d) :
    (∑ a : Cell (d+1) m, ∫ _x in segment (a i), second p (plane A a (j.succAbove r) j)) =
      angular p A j r := by
  let e : Cell d m × Fin m ≃ Cell (d+1) m :=
    (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Fin m) j)
  simp only [setIntegral_const,smul_eq_mul,segment_length]
  rw [← e.sum_comp (fun a => (1/(m:ℝ))*second p (plane A a (j.succAbove r) j)),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he (z : Fin m) : second p (plane A (e (a,z)) (j.succAbove r) j) = tax p (slices A j) r a 1 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have heq : plane A (e (a,z)) (j.succAbove r) j t = line (sectionAt (slices A j) t) r a := by
      change line A (j.succAbove r) (update (j.insertNth z a) j t) = _
      ext s
      simp only [Fin.update_insertNth,line,← Fin.insertNth_update,sectionAt,slices,mem_ofPred_eq]
    rw [heq,Ramp.span,inter_eq_self_of_subset_left (segment_sub t)]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0), one_mul]

def offer (opp : Bool) (A : Set (Cell n m)) (i j k l : Fin n) (a : Cell n m) (x : ℝ) :=
  mask opp (a k) x * A.indicator (rest A i j k l) a + 1/(m:ℝ) * A.indicator (extra opp A j k) a

omit [NeZero m] in
theorem offer_int (opp : Bool) (A : Set (Cell n m)) (i j k l : Fin n) (a : Cell n m) (t : Fin m) :
    IntegrableOn (offer opp A i j k l a) (segment t) :=
  ((mask_int opp t (a k)).mul_const _).add (integrableOn_const measure_Ioo_lt_top.ne)

def fund (opp : Bool) (A : Set (Cell n m)) (i j k l : Fin n) (a : Cell n m) (x : ℝ) :=
  (1/(m:ℝ)) * ∑ y, ∑ z, offer opp A i j k l (MinAxis.point a j k y z) x

omit [NeZero m] in
theorem fund_int (opp : Bool) (A : Set (Cell n m)) (i j k l : Fin n) (a : Cell n m) :
    IntegrableOn (fund opp A i j k l a) (segment (a i)) :=
  (integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => offer_int _ _ _ _ _ _ _ _).const_mul _

theorem collect_fund (opp : Bool) (A : Set (Cell n m)) {i j k l : Fin n} (hij : i ≠ j) (hki : k ≠ i) :
    (∑ a, ∫ x in segment (a i), fund opp A i j k l a x) = weightSum (part opp A i j k l) A / m := by
  let f (a : Cell n m) := ∫ x in segment (a i), offer opp A i j k l a x
  have he (a : Cell n m) : (∫ x in segment (a i), fund opp A i j k l a x) =
      1/(m:ℝ)*∑ y, ∑ z, f (MinAxis.point a j k y z) := by
    unfold fund
    rw [integral_const_mul,integral_finsetSum _ (fun y _ => integrable_finsetSum _
      fun z _ => offer_int _ _ _ _ _ _ _ _)]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [integral_finsetSum _ (fun z _ => offer_int _ _ _ _ _ _ _ _)]
    simp only [f,MinAxis.point,update_of_ne hij,update_of_ne hki.symm]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hc (a : Cell n m) : (m:ℝ)^2*f a = A.indicator (part opp A i j k l) a := by
    unfold f offer
    rw [integral_add ((mask_int _ _ _).mul_const _) (integrableOn_const measure_Ioo_lt_top.ne),
      integral_mul_const,setIntegral_const,smul_eq_mul,segment_length]
    by_cases ha : a ∈ A
    · simp only [indicator_of_mem ha,part,portion]
      field_simp
    · simp [ha]
  simp_rw [he]
  rw [← Finset.mul_sum,show (∑ a, ∑ y, ∑ z, f (MinAxis.point a j k y z)) =
    (m:ℝ) * ∑ a, ∑ z, f (update a k z) from sum_update j (fun a => ∑ z, f (update a k z)),
    sum_update,weightSum]
  simp_rw [← hc]
  rw [← Finset.mul_sum]
  field_simp

theorem direction (hp : 1 < p) {opp : Bool} (ht : PlaneTest p opp)
    (A : Set (Cell (d+1) m)) {i j k l : Fin (d+1)} {t u : Fin d}
    (ht₁ : i.succAbove t = j) (hu : j.succAbove u = k) (hki : k ≠ i) :
    1.001*Site.angular p A i t + (if opp then 0 else 0.36)*angular p A j u ≤
      position (badBase (tracks A j)) u + weightSum (part opp A i j k l) A / m := by
  have hij : i ≠ j := ht₁ ▸ i.ne_succAbove t
  have hjk : j ≠ k := hu ▸ j.ne_succAbove u
  rw [← collect_angles hp A i t hki,← collect_second A i j u,← collect_wall A i j u,ht₁,hu,
    ← collect_fund opp A hij hki,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  let I := plane A a j k
  let J := plane A a k j
  have hf := fund_int opp A i j k l a
  have h₁ := ((angles_int hp I (a i)).const_mul (1/(m:ℝ))).const_mul (1.001:ℝ)
  have h₂ := (integrableOn_const (C := second p J) (μ := volume) (s := segment (a i))
    measure_Ioo_lt_top.ne).const_mul (if opp then (0:ℝ) else 0.36)
  have h₃ : IntegrableOn (fun _ => B (poor I) 1) (segment (a i)) := integrableOn_const measure_Ioo_lt_top.ne
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂,
    ← integral_add h₃ hf]
  refine setIntegral_mono_on (h₁.add h₂) (h₃.add hf) (segment_measurable _) fun x hx => ?_
  have hflip (y z : Fin m) : y ∈ I z ↔ z ∈ J y := by
    change update (update a k z) j y ∈ A ↔ update (update a j y) k z ∈ A
    rw [update_comm hjk]
  have h := ht I J ⟨(segment_sub _ hx).1,(segment_sub _ hx).2.le⟩ hflip
  rw [ite_mul,zero_mul]
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Nat.cast_nonneg _))))
  exact Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => part_bound A a opp hij hjk hki hx y z

end JointEntropy.Grid.PentProjection
