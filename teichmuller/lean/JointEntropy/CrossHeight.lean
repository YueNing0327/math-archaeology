import JointEntropy.CrossDefs
import JointEntropy.CrossOmega
import JointEntropy.CrossCap

/-! High-scalar §1 (3). The lower bound uses one admissible label.
The upper bound uses the increasing segment only when the upper
endpoint is at most 1/6, and the global cap otherwise. -/
open Set
namespace JointEntropy.Cross

variable {l x a y v : ℝ}

private theorem upper_test {z : ℝ} (ha : 0 ≤ a)
    (h : ∀ v ∈ Icc (0:ℝ) a, ω P v-l*v ≤ z) : H l a ≤ z := by
  refine csSup_le ⟨_, 0, left_mem_Icc.mpr ha, rfl⟩ ?_
  rintro _ ⟨v,hv,rfl⟩
  exact h v hv

theorem h_apply (ha : a ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc 0 a) :
    ω P v-l*v ≤ H l a := by
  have hb : BddAbove ((fun w => ω P w-l*w) '' Icc 0 a) := by
    refine ⟨P-1+|l|, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    have hw' : w ∈ Icc (0:ℝ) 1 := ⟨hw.1,hw.2.trans ha.2⟩
    change ω P w-l*w ≤ P-1+|l|
    linarith only [omega_lip hw', mul_le_of_le_one_right
      (by norm_num [P] : 0 ≤ P-1) hw'.2,
      mul_le_mul_of_nonneg_right (neg_le_abs l) hw.1,
      mul_le_of_le_one_right (abs_nonneg l) hw'.2]
  exact le_csSup hb ⟨v,hv,rfl⟩

private theorem h_cap (hl : l = 1 ∨ l = 0.83) (ha : a ∈ Icc (0:ℝ) 1) :
    H l a ≤ cap l :=
  upper_test ha.1 fun _ hv => omega_cap hl ⟨hv.1, hv.2.trans ha.2⟩

theorem h_bounds (hl : l = 1 ∨ l = 0.83) (hx : 0 ≤ x)
    (ha : a ∈ Icc x y) (hy : y ≤ 1) :
    floorH l x ≤ H l a ∧ H l a ≤ topH l y := by
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨hx.trans ha.1,ha.2.trans hy⟩
  constructor
  · have hv : min x (1/6) ∈ Icc (0:ℝ) a :=
      ⟨le_min hx (by norm_num), (min_le_left _ _).trans ha.1⟩
    exact (sub_le_sub (omega_bounds ⟨hv.1,hv.2.trans ha'.2⟩).1 le_rfl).trans (h_apply ha' hv)
  · have hc := h_cap hl ha'
    rw [topH]
    split
    · rename_i he
      refine le_min hc (upper_test ha'.1 ?_)
      intro u hu
      have hy0 := ha'.1.trans ha.2
      have h' := omega_inc hl ⟨hu.1,hu.2.trans (ha.2.trans he)⟩
        ⟨hy0,he⟩ (hu.2.trans ha.2)
      exact h'.trans (sub_le_sub (omega_bounds ⟨hy0,hy⟩).2 le_rfl)
    · exact hc

theorem h_basic (hl : l = 1 ∨ l = 0.83) (ha : a ∈ Icc (0:ℝ) 1) :
    0 ≤ H l a ∧ H l a ≤ l ∧ H l a ≤ (P-1)*a := by
  have hl0 : 0 ≤ l := by rcases hl with rfl|rfl <;> norm_num
  refine ⟨?_, (h_cap hl ha).trans ?_, upper_test ha.1 ?_⟩
  · simpa [ω] using h_apply (l := l) ha (left_mem_Icc.mpr ha.1)
  · rcases hl with rfl|rfl <;> norm_num [cap]
  · intro v hv
    exact (sub_le_self _ (mul_nonneg hl0 hv.1)).trans
      ((omega_lip ⟨hv.1,hv.2.trans ha.2⟩).trans
        (mul_le_mul_of_nonneg_left hv.2 (by norm_num [P])))

end JointEntropy.Cross
