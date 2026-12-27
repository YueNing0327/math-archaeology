import JointEntropy.PentProjectionSum

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Five
variable [NeZero m] {i j k l : Fin 4}

def total (A : Set (Cell 4 m)) (i j k l : Fin 4) :=
  primary A i j + primary A j k + primary A k l + primary A l i - 4*V A

private theorem primary_eq (A : Set (Cell 4 m)) (hij : i ≠ j) :
    primary A i j = weightSum (gain A i j) A / m := by
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  rw [primary_side,gain_sum]

theorem total_eq (A : Set (Cell 4 m)) (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hli : l ≠ i) :
    total A i j k l = weightSum (excess4 A i j k l) A / m := by
  rw [total,primary_eq A hij,primary_eq A hjk,primary_eq A hkl,primary_eq A hli,V,seats]
  simp only [weightSum_eq,excess4,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem adjacent_eq (A : Set (Cell 4 m)) (i j k l : Fin 4) :
    weightSum (part false A i j k l) A / m + reserve A l i ≤ weightSum (excess4 A i j k l) A / m := by
  rw [reserve,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [weightSum_eq,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  have hok : a ∈ A := by simpa using ha
  have hn := Real.log_nonneg ((one_le_div (positive_line hok i)).mpr (range_le hok l i).2)
  simp only [part,full,one_mul,extra,Bool.false_eq_true,↓reduceIte,rest,tariff,delta_eq hok]
  unfold internal
  linarith only [hn]

theorem opposite_eq (A : Set (Cell 4 m)) (i j k l : Fin 4) :
    weightSum (part true A i j k l) A / m + weightSum (part true A k l i j) A / m +
      reserve A j k + reserve A l i = weightSum (excess4 A i j k l) A / m := by
  rw [reserve,reserve,← add_div,← add_div,← add_div]
  simp only [weightSum_eq,← Finset.sum_add_distrib]
  refine congrArg (· / (m:ℝ)) (Finset.sum_congr rfl fun a ha => ?_)
  have hok : a ∈ A := by simpa using ha
  have hr : rest A k l i j a = rest A i j k l a := by unfold rest excess4; ring
  simp only [part,hr,extra,↓reduceIte]
  have h := congrArg (· * rest A i j k l a) (complement (a i) (a k))
  unfold rest tariff at *
  linarith only [h,delta_eq hok l i,delta_eq hok j k]

theorem pay (hp : p ∈ Ioc (1:ℝ) 9.411) {opp : Bool} (ht : PlaneTest p opp)
    (A : Set (Cell 4 m)) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (l : Fin 4) :
    1.001*charge p A i j + (if opp then 0 else 0.36)*charge p A j k ≤
      secondary A j k + weightSum (part opp A i j k l) A / m := by
  obtain ⟨t,ht₁⟩ := Fin.exists_succAbove_eq hij.symm
  obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq hjk.symm
  have h := direction (l := l) hp.1 ht A ht₁ hu hki
  have h₁ : charge p A i j = angular p A i t := ht₁ ▸ charge_side p A i t
  have h₂ : charge p A j k = angular p A j u := hu ▸ charge_side p A j u
  have h₃ : secondary A j k = position (badBase (tracks A j)) u := hu ▸ secondary_side A j u
  rw [h₁,h₂,h₃]
  exact (add_le_add (mul_le_mul_of_nonneg_left (angular_le hp.1 _ _ _) (by norm_num)) le_rfl).trans h

theorem transfer_charge (hp : p ∈ Ioc (1:ℝ) 9.411) (A : Set (Cell 4 m)) (hij : i ≠ j) :
    0.118*charge p A i j ≤ reserve A i j := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  rw [charge_side]
  exact transfer_discount hp A rfl

theorem payments (hp : p ∈ Ioc (1:ℝ) 9.411) (hop : PlaneTest p true) (had : PlaneTest p false)
    (A : Set (Cell 4 m)) (hij : i ≠ j) (hjk : j ≠ k) (hkl : k ≠ l) (hli : l ≠ i) (hki : k ≠ i) :
    (1.001*charge p A i j + 0.118*charge p A j k + 1.001*charge p A k l + 0.118*charge p A l i ≤
      total A i j k l + secondary A j k + secondary A l i) ∧
    (1.001*charge p A i j + 0.36*charge p A j k + 0.118*charge p A l i ≤
      total A i j k l + secondary A j k) := by
  rw [total_eq A hij hjk hkl hli]
  have h₁ := pay hp hop A hij hjk hki l
  have h₂ := pay hp hop A hkl hli hki.symm j
  have h₃ := pay hp had A hij hjk hki l
  simp only [↓reduceIte,Bool.false_eq_true,zero_mul] at h₁ h₂ h₃
  constructor
  · linarith only [h₁,h₂,opposite_eq A i j k l,transfer_charge hp A hjk,transfer_charge hp A hli]
  · linarith only [h₃,adjacent_eq A i j k l,transfer_charge hp A hli]

theorem projection (hp : p ∈ Ioc (1:ℝ) 9.411) (hop : PlaneTest p true) (had : PlaneTest p false)
    (A : Set (Cell 4 m)) (e : Order4) :
    Projection ((∑ i, M A e i) - 4*V A) (C A e) (X p A e) := by
  have both (i : Fin 4) :
      (1.001*X p A e i + 0.118*X p A e (i+1) + 1.001*X p A e (i+2) + 0.118*X p A e (i+3) ≤
        (∑ t, M A e t) - 4*V A + C A e i + C A e (i+2)) ∧
      (1.001*X p A e i + 0.36*X p A e (i+1) + 0.118*X p A e (i+3) ≤
        (∑ t, M A e t) - 4*V A + C A e i) := by
    have h := payments hp hop had A (i := e (i-1)) (j := e i) (k := e (i+1)) (l := e (i+2))
      (e.injective.ne (by fin_cases i <;> decide)) (e.injective.ne (by fin_cases i <;> decide))
      (e.injective.ne (by fin_cases i <;> decide)) (e.injective.ne (by fin_cases i <;> decide))
      (e.injective.ne (by fin_cases i <;> decide))
    have hsum := Equiv.sum_comp (Equiv.addLeft (i-1)) (M A e)
    rw [Fin.sum_univ_four] at hsum
    rw [← hsum]
    simpa only [Equiv.coe_addLeft,M,C,X,total,add_zero,sub_add_cancel,add_sub_cancel_right,
      show i-1+2 = i+1 by fin_cases i <;> decide,show i-1+3 = i+2 by fin_cases i <;> decide,
      show i+2-1 = i+1 by fin_cases i <;> decide,show i+3-1 = i+2 by fin_cases i <;> decide,
      show i+1+1 = i+2 by rw [add_assoc]; rfl,show i+2+1 = i-1 by fin_cases i <;> decide,
      show i+3 = i-1 by fin_cases i <;> decide,show i-1-1 = i+2 by fin_cases i <;> decide] using h
  exact ⟨fun _ => charge_nonneg hp.1 _ _ _,fun i => (both i).1,fun i => (both i).2⟩

end JointEntropy.Grid.PentProjection
