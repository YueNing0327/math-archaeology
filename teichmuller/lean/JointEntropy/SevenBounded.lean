import JointEntropy.SevenRows
import JointEntropy.Corrected

/-! Geometric form of seven-next §2 with the full exponent window.
The row measure, actual displacement, corrected entropy and height kernel
are all the original ones. No numerical or geometric inequality is assumed. -/
noncomputable section
open MeasureTheory Function Set
namespace JointEntropy

variable {Y : Type*} [MeasurableSpace Y] {δ : Measure Y} [IsProbabilityMeasure δ]
    {b p R : ℝ}

private theorem rate_seven : rate (1/6) ∈ Ioc (0:ℝ) (1/8) :=
  Ioo_subset_Ioc_self (rate_strict_bounds ⟨le_rfl, by norm_num⟩)

private theorem row_window_finite (R : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo 0 R)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩

/-- Both versions of the 0.90 estimate for rows in a bounded positive window.
Only the conditional version needs b > 0. -/
theorem seven_second_bounded {I : Y → Set ℝ}
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : Y × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Ioc (1:ℝ) 7.141)
    (he : δ.real {y | 0 < height (1/6) (I y)} = b) :
    let v := fun y => height (1/6) (I y)
    let T₂ := rawT2 b p δ v
    T₂ ≤ 0.90 * entropy volume (occ δ (rows I)) ∧
    (0 < b → T₂ / b ≤ 0.90 * entropy volume (occ (badLaw δ v) (rows I))) := by
  intro v T₂
  have := row_window_finite R
  have hf := rows_measurable hI
  have hf01 (y : Y) := rowIndicator_binary (I y)
  obtain ⟨hm, hv, hv0, hg⟩ := initial_data (δ := δ) rate_seven.1.le hf hf01
    (row_height hR hs hI (by norm_num : (0:ℝ) ≤ 1/6))
  have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
    fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
  rw [entropy_restrict hsupp, entropy_restrict (δ := badLaw δ v) hsupp]
  exact ⟨seven_total hp rate_seven he hf hf01 hm hv hv0 hg, fun hb =>
    seven_bad_bound hp (Ioc_subset_Icc_self rate_seven) hb he hf hf01 hm hv hv0 hg⟩

private theorem row_width {I : ℝ → Set ℝ} (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (y : ℝ) :
    (∫ x in Ioo 0 R, rows I y x) = volume.real (I y) := by
  have hm : MeasurableSet (I y) := measurable_prodMk_left hI
  unfold rows rowIndicator
  rw [integral_indicator hm, setIntegral_const, measureReal_restrict_apply hm,
    inter_eq_self_of_subset_left (hs y), smul_eq_mul, mul_one]

/-- seven-next.md §2 (3). The measurable row base D has length 1.
W is the integral of the lengths of good rows (not their conditional mean).
If b = 1 then P = J = E = 0 and goodCredit is defined to be zero. -/
theorem seven_next_bounded {D : Set ℝ} {I : ℝ → Set ℝ}
    {S L Lstar h₂ N E : ℝ}
    (hD : MeasurableSet D) (hlen : volume D = 1) (hS : 0 ≤ S) (hDs : D ⊆ Ioo 0 S)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Ioc (1:ℝ) 7.141)
    (he : (volume.restrict D).real {y | 0 < height (1/6) (I y)} = b)
    (hb : b ∈ Ioc (0:ℝ) 1)
    (hL : 0 < L) (hLstar : L ≤ Lstar) (hh : 0 ≤ h₂)
    (hN : 0 < N) (hN' : N ≤ L - 0.90*h₂) :
    let ρ := rate (1/6)
    let P := min (L*(1-b)) N
    let J := min (-2*L*Real.log b) (P/ρ)
    let ν := (volume : Measure ℝ).restrict D
    let v := fun y => height (1/6) (I y)
    let bad := {y | 0 < v y}
    let V₂ := ∫ y in bad, v y ∂ν
    let T₂ := rawT2 b p ν v
    let W := ∫ y in badᶜ, volume.real (I y) ∂ν
    E ∈ Icc 0 ((P-ρ*J)/(1+2*ρ)) →
      J * V₂ + goodCredit b E W - E * (∫ y in bad, (volume.real (I y) - 2*v y) ∂ν)
        ≤ Lstar * correctedEntropy D I - h₂ * T₂ := by
  intro ρ P J ν v bad V₂ T₂ W hE
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have := row_window_finite R
  have hf := rows_measurable hI
  have hf01 (y : ℝ) := rowIndicator_binary (I y)
  obtain ⟨hm, hv, hv0, hg⟩ := initial_data (δ := volume.restrict D) rate_seven.1.le hf hf01
    (row_height hR hs hI (by norm_num : (0:ℝ) ≤ 1/6))
  have hstar := entropy_le_corrected hD hS hDs hR hs hI
  have hsupp : ∀ y x, x ∉ Ioo 0 R → rows I y x = 0 :=
    fun y x hx => indicator_of_notMem (mt (@hs y x) hx) (fun _ => (1:ℝ))
  rw [entropy_restrict hsupp] at hstar
  have h := seven_raw (P := P) (J := J) hp rate_seven hb he hf hf01 hm hv hv0 hg
    hstar hL hLstar hh hN hN' rfl rfl hE.1 hE.2
  simp_rw [row_width hs hI] at h
  exact h

end JointEntropy
