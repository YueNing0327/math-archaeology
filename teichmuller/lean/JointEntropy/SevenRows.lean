import JointEntropy.Seven
import JointEntropy.Joint
import JointEntropy.Scale

/-! Seven-next §2 on a single row space. The bad and good laws are derived
from v. The three row integrals below are with respect to the *original*
law; the factor b/(1-b) is not applied to a conditional expectation. -/
noncomputable section
open MeasureTheory Function Set
namespace JointEntropy

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {δ : Measure Y} [IsProbabilityMeasure δ]
    {v : Y → ℝ} {f : Y → X → ℝ} {p b ρ L Lstar h₂ N P J E Hstar : ℝ}

/-- Contribution of the width exclusive to good rows. The all-bad
case is a separate definition, not a convention for division by zero. -/
def goodCredit (b E W : ℝ) : ℝ := if b = 1 then 0 else b * E / (1-b) * W

/-- The original T₂ against the entropy of the conditional bad-row diagram. -/
theorem seven_bad_bound
    (hp : p ∈ Ioc (1:ℝ) 7.141) (hρ : ρ ∈ Icc (0:ℝ) (1/8))
    (hb : 0 < b) (he : δ.real {y | 0 < v y} = b)
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    rawT2 b p δ v / b ≤ 0.90 * entropy μ (occ (badLaw δ v) f) := by
  obtain ⟨hbad, hi, _, _⟩ := bad_data hm hv hv0 hb he
  rw [rawT2_eq p hm hv hv0 hb he]
  exact second_bound_seven hb hp hρ hf hf01 hm hi hv0 hgeo

/-- Equation (3) for an arbitrary directed row potential. No numerical
certificate, overlap bound on averages or estimate for T₂ is an input. -/
theorem seven_raw
    (hp : p ∈ Ioc (1:ℝ) 7.141) (hρ : ρ ∈ Ioc (0:ℝ) (1/8))
    (hb : b ∈ Ioc (0:ℝ) 1) (he : δ.real {y | 0 < v y} = b)
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ)
    (hstar : entropy μ (occ δ f) ≤ Hstar)
    (hL : 0 < L) (hLstar : L ≤ Lstar) (hh : 0 ≤ h₂)
    (hN : 0 < N) (hN' : N ≤ L - 0.90*h₂)
    (hP : P = min (L*(1-b)) N) (hJ : J = min (-2*L*Real.log b) (P/ρ))
    (hE : 0 ≤ E) (hE' : E ≤ (P-ρ*J)/(1+2*ρ)) :
    J * (∫ y in {y | 0 < v y}, v y ∂δ)
      + goodCredit b E (∫ z in {y | 0 < v y}ᶜ, ∫ x, f z x ∂μ ∂δ)
      - E * (∫ y in {y | 0 < v y}, ((∫ x, f y x ∂μ) - 2*v y) ∂δ)
      ≤ Lstar * Hstar - h₂ * rawT2 b p δ v := by
  obtain ⟨hbad, hi, _, _⟩ := bad_data hm hv hv0 hb.1 he
  have hT := seven_bad_bound hp (Ioc_subset_Icc_self hρ) hb.1 he hf hf01 hm hv hv0 hgeo
  have hmem := fun y x => binary_mem (hf01 y x)
  have hcol (x : X) : Integrable (fun y => f y x) δ :=
    binary_integrable (hf.comp measurable_prodMk_right) (fun y => hf01 y x)
  rw [funext (mixture hm hcol he)] at hstar
  rcases hb.2.eq_or_lt with h | h
  · subst h
    have hP0 : P = 0 := by simpa [min_eq_left hN.le] using hP
    have hJ0 : J = 0 := by simpa [hP0] using hJ
    have hE0 : E = 0 := le_antisymm (by simpa [hP0, hJ0] using hE') hE
    simp only [hJ0, hE0, goodCredit, ite_true, zero_mul, add_zero, sub_zero]
    simp only [sub_self, zero_mul, zero_add, one_mul] at hstar
    rw [div_one] at hT
    exact seven_next_all_bad (occ_mem_all hmem) hh (by linarith only [hN, hN', hLstar]) hT hstar

  obtain ⟨hgood, hz⟩ := good_data hm hv0 h he
  have hi' (ν : Measure Y) [IsProbabilityMeasure ν] : Integrable (uncurry f) (ν.prod μ) :=
    binary_integrable hf (fun q => hf01 q.1 q.2)
  have htest : ∀ᵐ y ∂badLaw δ v, ∀ᵐ z ∂goodLaw δ v, v y ≤
      ∫ x, diffCost (1/2) ρ (f y x) (f z x) ∂μ := by
    filter_upwards with y
    filter_upwards [hz] with z hzero
    have hc (u w : ℝ) : u * (1-w)/2 + ρ*w*(1-u) = diffCost (1/2) ρ u w := by
      unfold diffCost
      ring
    simpa only [hzero, sub_zero, hc] using hgeo y z
  have hout := seven_next (hi' (badLaw δ v)) (hi' (goodLaw δ v)) hmem hmem hi htest
    ⟨hb.1, h⟩ hρ.1 hL hLstar hh hN hN' hP hJ hE hE' hT hstar
  have hbad_int (w : Y → ℝ) :
      (∫ y in {y | 0 < v y}, w y ∂δ) = b * ∫ y, w y ∂badLaw δ v := by
    rw [← he, badLaw, undo_law]
  have hgood_int (w : Y → ℝ) :
      (∫ y in {y | 0 < v y}ᶜ, w y ∂δ) = (1-b) * ∫ y, w y ∂goodLaw δ v := by
    have hs : MeasurableSet {y | 0 < v y} := measurableSet_lt measurable_const hm
    rw [← he, ← probReal_compl_eq_one_sub hs, goodLaw, undo_law]
  rw [goodCredit, ite_eq_right h.ne, hbad_int, hgood_int, hbad_int]
  exact hout

/-- Original-diagram 0.90 bound, valid also for an empty second layer. -/
theorem seven_total
    (hp : p ∈ Ioc (1:ℝ) 7.141) (hρ : ρ ∈ Ioc (0:ℝ) (1/8))
    (he : δ.real {y | 0 < v y} = b)
    (hf : Measurable (uncurry f)) (hf01 : ∀ y x, f y x = 0 ∨ f y x = 1)
    (hm : Measurable v) (hv : Integrable v δ) (hv0 : ∀ y, 0 ≤ v y)
    (hgeo : ∀ y z, v y - v z ≤
      ∫ x, (f y x * (1-f z x)/2 + ρ * f z x * (1-f y x)) ∂μ) :
    rawT2 b p δ v ≤ 0.90 * entropy μ (occ δ f) := by
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  rcases hb.1.eq_or_lt with h | h
  · -- Every positive superlevel set is null. We need no particular
    -- value for the height factor at the empty base.
    have hz : rawT2 b p δ v = 0 := by
      unfold rawT2
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have hsub : {y | t < v y} ⊆ {y | 0 < v y} := fun _ hy => (mem_Ioi.mp ht).trans hy
      have hz' : level δ v t = 0 :=
        le_antisymm ((measureReal_mono hsub).trans (by rw [he, h])) measureReal_nonneg
      rw [hz', zero_mul]
    rw [hz]
    exact mul_nonneg (by norm_num) (integral_nonneg fun x =>
      H_nonneg (occ_mem_all (fun y x => binary_mem (hf01 y x)) x))
  have ht : (0:ℝ) ∈ Icc 0 (cap ρ b) :=
    ⟨le_rfl, (le_cap_iff hρ.1).mpr ⟨by simpa using sub_nonneg.mpr hb.2, price_nonneg hb⟩⟩
  have hT := seven_bad_bound hp (Ioc_subset_Icc_self hρ) h he hf hf01 hm hv hv0 hgeo
  rw [rawT2_eq p hm hv hv0 h he] at hT
  have hw := joint_of_second ⟨h, hb.2⟩ he hρ.1 ht (by norm_num) hf hf01 hm hv hv0 hgeo hT
  rw [zero_mul, zero_add, mul_zero, sub_zero, one_div, inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 0.90)] at hw
  exact hw

end JointEntropy
