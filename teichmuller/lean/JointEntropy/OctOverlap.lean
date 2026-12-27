import JointEntropy.OctBudgetDefs
import JointEntropy.MidFirstTransverse
import JointEntropy.Eight
import JointEntropy.Bounded

/-! Eight-dimensional overlap, eight.md §1 (1) and (3).
Use the real height-only kernel for all proportions. Reserving only the
coefficient needed to pay H₂ is what permits the smaller of the two credits. -/
noncomputable section
open MeasureTheory Function Set
namespace JointEntropy.Oct

private theorem rho_rate : rho = JointEntropy.rate (1/6) := by
  rw [rho, JointEntropy.rate, div_div]
  norm_num [← mul_assoc]

variable {U : Set ℝ} {I : ℝ → Set ℝ} {R S b p L h₂ : ℝ}
    [IsProbabilityMeasure ((volume : Measure ℝ).restrict U)]

/-- All admissible prices with the same actual height kernel and the
same corrected entropy. No estimate on the entropy of a diagram is input. -/
theorem mid_corrected_allocation
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Icc (6.696:ℝ) 6.697) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b) :
    let v := fun y => height (1/6) (I y)
    let T := rawT2 b p (volume.restrict U) v
    0 ≤ T ∧ ∀ t ∈ Icc 0 (cap rho b),
      t * (∫ y in U, v y) + (1-rho*t)/0.89*T ≤ correctedEntropyAt (1/6) U I := by
  intro v T
  have hp' : p ∈ Ioc (1:ℝ) 6.70 := ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  rw [rho_rate]
  have hd : (1/6:ℝ) ∈ Icc (1/6) 0.173 := by norm_num
  have hr := rate_strict_bounds hd
  have hf := rows_measurable hI
  have hf01 (y : ℝ) := rowIndicator_binary (I y)
  obtain ⟨hm, hv, hv0, hg⟩ := initial_data (δ := volume.restrict U) hr.1.le hf hf01
    (row_height hR hs hI (by norm_num : (0:ℝ) ≤ 1/6))
  constructor
  · have hprob := (bad_data hm hv hv0 hb.1 he).1
    unfold T
    rw [rawT2_eq p hm hv hv0 hb.1 he]
    exact T2_nonneg hb.1.le hp'.1
  intro t ht
  have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
    fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
  have hstar := entropy_le_corrected_at hd hU hS hUs hR hs hI
  rw [entropy_restrict hsupp] at hstar
  exact (JointEntropy.eight hb he hp' (Ioo_subset_Ioc_self hr) ht hf hf01 hm hv hv0 hg).trans hstar

/-- The minimum is taken before multiplying by volume. No lower bound
on b beyond positivity and no small/large b split is necessary. -/
theorem mid_overlap
    (hU : MeasurableSet U) (hS : 0 ≤ S) (hUs : U ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Icc (6.696:ℝ) 6.697) (hb : b ∈ Ioc (0:ℝ) 1)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b)
    (h₂0 : 0 ≤ h₂) (hN : 0 < L-0.89*h₂) :
    let v := fun y => height (1/6) (I y)
    min (L*cap rho b) (A₀*(L-0.89*h₂)) * (∫ y in U, v y) ≤
      L*correctedEntropyAt (1/6) U I - h₂*rawT2 b p (volume.restrict U) v := by
  obtain ⟨hT, h⟩ := mid_corrected_allocation hU hS hUs hR hs hI hp hb he
  have hr : 0 < rho := one_div_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hl : 0 < L := by linarith only [hN, h₂0]
  rw [show A₀ = 1/rho by simp [rho,A₀]]
  exact eight_reserve hb hr hl (by norm_num : (0:ℝ) < 0.89) ⟨hN.le, le_rfl⟩ hT le_rfl h

end JointEntropy.Oct
