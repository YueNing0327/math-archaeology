import JointEntropy.PentPoolCap

noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

open MeasureTheory PentProjection
variable [NeZero m] {p : ℝ}

def amount (A : Set (Fin m)) (p s : ℝ) := ∑ i, item p A i s

theorem amount_int (hp : 1 < p) (A : Set (Fin m)) :
    IntegrableOn (amount A p) (Set.Ioo (0:ℝ) 1) :=
  integrable_finsetSum _ fun i _ => item_int hp A i

omit [NeZero m] in
theorem amount_fee (A : Set (Fin m)) (p s : ℝ) :
    amount A p s = fee (s*m) (tariff (s*m)) A / m * density p s := by
  simp only [amount,item,← sum_mul,← sum_div]; rfl

theorem own_price (hp : 1 < p) (A : Set (Fin m)) :
    (∑ k ∈ Finset.range (Nat.factorial m), price p (layer A k)) ≤ mesh m * price p A := by
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  change (∑ k ∈ Finset.range (Nat.factorial m), (∫ s in Set.Ioo (0:ℝ) 1, amount (layer A k) p s) / m) ≤
    mesh m * ((∫ s in Set.Ioo (0:ℝ) 1, amount A p s) / m)
  rw [← sum_div,← mul_div_assoc,← integral_finsetSum _ (fun _ _ => amount_int hp _),← integral_const_mul]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    (integrable_finsetSum _ fun _ _ => amount_int hp _) ((amount_int hp _).const_mul _)
    measurableSet_Ioo ?_) hm
  intro s hs
  have h := mul_nonneg hs.1.le hm
  simp only [amount_fee,upper_fee h (layer_best A _).1,← sum_mul,← sum_div,← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (own A h (fun _ => le_rfl)) hm)
    (density_nonneg hp hs)

theorem cross_price (hp : 1 < p) (F : Fin m → Set (Fin m)) :
    (∑ k ∈ Finset.range (Nat.factorial m), ∑ x, price p (rows (pooled F k) x)) ≤
      mesh m * ∑ x, price p (rows F x) := by
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  let total (G : Fin m → Set (Fin m)) (s : ℝ) := ∑ x, amount (rows G x) p s
  have hi (G : Fin m → Set (Fin m)) : IntegrableOn (total G) (Set.Ioo (0:ℝ) 1) :=
    integrable_finsetSum _ fun _ _ => amount_int hp _
  have eq (G : Fin m → Set (Fin m)) : (∑ x, price p (rows G x)) =
      (∫ s in Set.Ioo (0:ℝ) 1, total G s) / m := by
    unfold total price
    rw [integral_finsetSum _ (fun _ _ => amount_int hp _),sum_div]; rfl
  simp_rw [eq]
  rw [← sum_div,← mul_div_assoc,← integral_finsetSum _ (fun _ _ => hi _),← integral_const_mul]
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    (integrable_finsetSum _ fun _ _ => hi _) ((hi _).const_mul _) measurableSet_Ioo ?_) hm
  intro s hs
  have h := mul_nonneg hs.1.le hm
  simp only [total,amount_fee,← sum_mul,← sum_div,← mul_assoc,← mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (across h (tariff_nonneg h) F) hm) (density_nonneg hp hs)

end JointEntropy.Grid.Pool
