import JointEntropy.PentPoolCross
import JointEntropy.PentPoolLimit

noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

open MeasureTheory PentProjection
variable {p s : ℝ}

def tariff (s : ℝ) (i : Fin m) := min 1 (s / size (Set.Ici i))
theorem tariff_nonneg (hs : 0 ≤ s) (i : Fin m) : 0 ≤ tariff s i :=
  le_min zero_le_one (div_nonneg hs (size_nn _))

def chargeAt (s : ℝ) (A : Set (Fin m)) (i : Fin m) :=
  (1-bit A i) * min s (∑ j, if i < j then bit A j * tariff s j else 0)

theorem item_mem (hs : 0 ≤ s) (A : Set (Fin m)) (i : Fin m) :
    chargeAt s A i ∈ Set.Icc 0 s := by
  have h : 0 ≤ ∑ j, if i < j then bit A j * tariff s j else 0 :=
    sum_nonneg fun j _ => ite_nonneg (mul_nonneg (by unfold bit; split <;> norm_num)
      (tariff_nonneg hs _)) le_rfl
  unfold chargeAt
  by_cases hi : i ∈ A
  · simpa [bit,hi] using hs
  simp only [bit,hi,ite_false,sub_zero,one_mul] at h ⊢
  exact ⟨le_min hs h,min_le_left _ _⟩

theorem full_rate (hs : 0 ≤ s) (hu : IsUpperSet A) {i : Fin m} (hi : i ∉ A) :
    chargeAt s A i = min s (size A) := by
  have he : (∑ j, if i < j then bit A j * tariff s j else 0) = ∑ j, bit A j * tariff s j := by
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp [h]
    have hj : j ∉ A := fun hj => hi (hu (le_of_not_gt h) hj)
    simp [bit,hj]
  rw [chargeAt,he,show bit A i = 0 from ite_eq_right hi,sub_zero,one_mul]
  apply le_antisymm
  · refine min_le_min le_rfl ?_
    rw [← sum_bit]
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (by unfold bit; split <;> norm_num) (min_le_left _ _)
  refine le_min (min_le_left _ _) ?_
  rcases (size_nn A).eq_or_lt with hz|hz
  · exact (min_le_right _ _).trans (hz ▸ sum_nonneg fun j _ =>
      mul_nonneg (by unfold bit; split <;> norm_num) (tariff_nonneg hs _))
  rw [show min s (size A) = (∑ j, bit A j)*min 1 (s/size A) by
    rw [sum_bit,mul_min_of_nonneg _ _ hz.le,mul_one,mul_div_cancel₀ _ hz.ne',min_comm],sum_mul]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ A
  · simp only [bit,hj,ite_true,one_mul,tariff]
    apply min_le_min le_rfl (div_le_div_of_nonneg_left hs _ _)
    · exact Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr ⟨j,Set.mem_Ici.mpr le_rfl⟩)
    exact Nat.cast_le.mpr (Set.ncard_le_ncard fun _ h => hu (Set.mem_Ici.mp h) hj)
  simp [bit,hj]

theorem upper_fee (hs : 0 ≤ s) (hu : IsUpperSet A) :
    fee s (tariff s) A = ((m:ℝ)-size A) * min s (size A) := by
  rw [show (m:ℝ)-size A = ∑ i, (1-bit A i) by rw [sum_sub_distrib,sum_bit]; simp,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ A
  · simp [bit,h]
  rw [show bit A i = 0 from ite_eq_right h,sub_zero,one_mul]
  simpa only [chargeAt,show bit A i = 0 from ite_eq_right h,sub_zero,one_mul] using full_rate hs hu h

variable [NeZero m]
def item (p : ℝ) (A : Set (Fin m)) (i : Fin m) (s : ℝ) :=
  chargeAt (s*m) A i / m * density p s
def price (p : ℝ) (A : Set (Fin m)) :=
  (∫ s in Set.Ioo (0:ℝ) 1, ∑ i, item p A i s) / m

theorem item_int (hp : 1 < p) (A : Set (Fin m)) (i : Fin m) :
    IntegrableOn (item p A i) (Set.Ioo (0:ℝ) 1) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  refine (integrable_cap hp 1).mono' (Measurable.aestronglyMeasurable ?_) ?_
  · unfold item chargeAt tariff density
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have h := item_mem (mul_nonneg hs.1.le hm.le) A i
  rw [item,Real.norm_of_nonneg (mul_nonneg (div_nonneg h.1 hm.le) (density_nonneg hp hs)),min_eq_left hs.2.le]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hm).mpr h.2) (density_nonneg hp hs)

theorem price_upper (hp : 1 < p) (hu : IsUpperSet A) : price p A = premium p A := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  rw [← Site.direct_upper hp hu,price,Site.direct,integral_finsetSum _ (fun i _ => item_int hp A i)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ A
  · simp [item,chargeAt,bit,h,Site.atom]
  rw [Site.atom,ite_eq_right h,show A ∩ Set.Ioi i = A from Set.inter_eq_left.mpr
    (fun _ hj => lt_of_not_ge fun he => h (hu he hj)),← integral_cap hp (frac_mem A)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  rw [item,full_rate (mul_nonneg hs.1.le hm.le) hu h,← min_div_div_right hm.le,mul_div_cancel_right₀ _ hm.ne']
  rfl

end JointEntropy.Grid.Pool
