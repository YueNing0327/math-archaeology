import JointEntropy.SeptRows
import JointEntropy.SevenBounded

/-! The short branch uses the pure overlap part of the seven-dimensional
allocation: L = Lstar = N = 1, h₂ = E = 0. The direct row comparison
is charged only with weight h. -/
open MeasureTheory Set
namespace JointEntropy.Sept
variable {q p z b M R : ℝ} {U : Set ℝ} {I : ℝ → Set ℝ}

private theorem original_eq (P : Low.Tariff) (A : Set ℝ) :
    1-volume.real A*Low.removedCost P A =
      psi (volume.real A) - volume.real A * positivePrice P.F
        (2*Real.log 2*height (1/6) A/volume.real A - Real.log (volume.real A)) -
        2*Real.log 2*height (1/6) A := by
  have h : volume.real A * verticalCost A =
      -volume.real A * Real.log (volume.real A) + 2*Real.log 2*height (1/6) A :=
    corrected_section A
  rw [← verticalCost_eq, psi, Low.removedCost]
  linarith only [h]

private theorem short_account {r D b s c A B E V O W : ℝ}
    (hh : 0 ≤ r) (ha : 0 ≤ 1-r) (ho : E + O ≤ 1-A) (hc : c*V ≤ E)
    (hd : A-B ≤ W) (hr : 0 ≤ D*b^2 + (1-r)*O - r*W + (s+(1-r)*c)*V) :
    0 ≤ 1-A-r*(1-B)+D*b^2+s*V := by
  linarith only [hr, mul_le_mul_of_nonneg_left (add_le_add_left hc O |>.trans ho) ha,
    mul_le_mul_of_nonneg_left hd hh]

/-- No height-kernel credit is required. At b = 0 the cap is zero
and the right side is nonnegative even without forming a bad-row law. -/
theorem cap_overlap
    (hU : MeasurableSet U) (hlen : volume U = 1)
    (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M) (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1})
    (hp : p ∈ Ioc (1:ℝ) 7.141)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b) :
    cap (1/A₀) b * (∫ y in U, height (1/6) (I y)) ≤ correctedEntropy U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hb : b ∈ Icc (0:ℝ) 1 := by rw [← he]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  have hρ : 0 < JointEntropy.rate (1/6) := (rate_strict_bounds ⟨le_rfl, by norm_num⟩).1
  have hr : 1/A₀ = JointEntropy.rate (1/6) := by
    rw [A₀, JointEntropy.rate, div_div]
    norm_num [← mul_assoc]
  rw [hr]
  rcases hb.1.eq_or_lt with hzero | hb0
  · rw [← hzero, show cap (JointEntropy.rate (1/6)) 0 = 0 by
      rw [cap, price, Real.log_zero, mul_zero, sub_zero, mul_one,
        min_eq_right (one_div_nonneg.mpr hρ.le)], zero_mul]
    exact (integral_nonneg fun x => H_nonneg
      (occ_mem_all (fun y x => rowIndicator_mem (I y) x) x)).trans
        (entropy_le_corrected hU hS hUs hR hs hI)
  have hnext := seven_next_bounded (L := 1) (Lstar := 1) (h₂ := 0) (N := 1) (E := 0)
    hU hlen hS hUs hR hs hI hp he ⟨hb0,hb.2⟩ zero_lt_one le_rfl le_rfl zero_lt_one (by norm_num)
  dsimp only at hnext
  rw [one_mul, min_eq_left (sub_le_self 1 hb.1), mul_one] at hnext
  let ρ := JointEntropy.rate (1/6)
  have hJ : min (-2*Real.log b) ((1-b)/ρ) = cap ρ b := by
    rw [cap, price, min_comm, one_div, div_eq_inv_mul]
  rw [hJ] at hnext
  have hc := ((le_cap_iff hρ).mp (le_refl (cap ρ b))).1
  specialize hnext ⟨le_rfl, div_nonneg (sub_nonneg.mpr hc) (by positivity)⟩
  have hvl := (row_geometry (δ := volume.restrict U) hR hs hI).2.2.2.2.2
  have hv : (∫ y in {y | 0 < height (1/6) (I y)}, height (1/6) (I y) ∂volume.restrict U) =
      ∫ y in U, height (1/6) (I y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      le_antisymm (not_lt.mp hy) (hvl y).1
  simpa only [hv, goodCredit, mul_zero, zero_div, ite_self, zero_mul, add_zero,
    sub_zero, one_mul] using hnext

theorem small_plane
    (hU : MeasurableSet U) (hlen : volume U = 1) (hS : 0 ≤ M) (hUs : U ⊆ Ioo 0 M)
    (hR : 0 ≤ R) (hs : ∀ y, I y ⊆ Ioo 0 R)
    (hI : MeasurableSet {z : ℝ × ℝ | z.2 ∈ I z.1}) (hf : (range I).Finite)
    (hq : admissible q) (hp : p ∈ Icc (7.140:ℝ) 7.141) (hz : z ∈ Ioc (0:ℝ) 2.65)
    (he : (volume.restrict U).real {y | 0 < height (1/6) (I y)} = b)
    (hpaid : ∀ l v : ℝ, 0 < b → 0 < l → v ∈ Icc 0 (l/2) → 0 ≤ D p z*b+rowCost p z b l v) :
    0 ≤ Low.planeBalance (tariff hq) p b (h p z) 0 (D p z) (s p z) U I := by
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hlen]⟩
  have hp' : 1 < p := by linarith only [hp.1]
  have hh := h_mem hp' hz.1
  have ha := sub_nonneg.mpr hh.2
  have hc := cap_overlap hU hlen hS hUs hR hs hI (show p ∈ Ioc (1:ℝ) 7.141 from ⟨hp',hp.2⟩) he
  have ho := Low.area_original_le hU hS hUs hR hs hI (tariff hq)
  dsimp only at ho
  simp_rw [← original_eq] at ho
  have hd := direct_bound hU hlen hS hUs hR hs hI hf hq
  have hw := row_budget hR hs hI hf hq ha he hpaid
  simp only [Low.planeBalance, zero_mul, sub_zero]
  exact short_account hh.1 ha ho hc hd hw

end JointEntropy.Sept
