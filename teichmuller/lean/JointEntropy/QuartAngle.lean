import JointEntropy.QuartDefs
import JointEntropy.CrossOmega
import JointEntropy.QuartAngleCheck
import JointEntropy.QuartAngleMono

/-! Position transfer, four.md §2 (3). The error is charged to the empty
length 1-q, not to the whole line. The two certificates use L=4/5 and L=1. -/
namespace JointEntropy.Grid.Quart
open Set Real
open JointEntropy.Cross (ω P omega_bounds omega_lip)

private theorem angle_radical {q L c : ℝ} (hL : L ∈ Icc (4/5:ℝ) 1)
    (hc : (1/L = 1.25 ∧ c = 0) ∨ (1/L = 1 ∧ c = 0.07))
    (hq : q ∈ Ioc (0:ℝ) 1) (h : L*q ≤ 1/2) :
    (ω P q-c)*(1-q) + (2+1/L)*q ≤ 2*q*√(2/(L*q)) := by
  have hL₀ : 0 < L := by linarith only [hL.1]
  have hq₀ := hq.1
  have hu : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  have hq' : q ≤ 0.625 := by linarith only [h, mul_le_mul_of_nonneg_right hL.1 hq₀.le]
  have hs : (2*q*√(2/(L*q)))^2 = 8*(1/L)*q := by
    rw [mul_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  rcases le_total q 0.01 with ha|ha
  · have hr : 1 ≤ 1/L := (one_le_div hL₀).mpr hL.2
    have hr' : 1/L ≤ 1.25 := (div_le_iff₀ hL₀).mpr (by linarith only [hL.1])
    have hc' : 0 ≤ c := by rcases hc with h|h <;> norm_num [h.2]
    have hω : ω P q ≤ 12.1*q := by
      convert omega_lip ⟨hq₀.le,hq.2⟩ using 1
      norm_num [P]
    calc
      _ ≤ 16*q := by
        linarith only [mul_le_mul_of_nonneg_right hω hu, mul_nonneg hc' hu,
          mul_le_mul_of_nonneg_right hr' hq₀.le, sq_nonneg q, hq₀]
      _ ≤ _ := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [hs]
        linarith only [mul_le_mul_of_nonneg_right ha hq₀.le,
          mul_le_mul_of_nonneg_right hr hq₀.le, hq₀]
  · have hω := (omega_bounds (s := q) ⟨hq₀.le,hq.2⟩).2
    refine (add_le_add (mul_le_mul_of_nonneg_right (sub_le_sub hω le_rfl) hu) le_rfl).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    exact angle_box hc ⟨ha,hq'⟩

private theorem angle_endpoint {L q c : ℝ} (hL : L ∈ Icc (4/5:ℝ) 1)
    (hc : (1/L = 1.25 ∧ c = 0) ∨ (1/L = 1 ∧ c = 0.07))
    (hq : q ∈ Ioc (0:ℝ) 1) :
    kernel P q - q*(D₂ (L*q)-D₂ L) ≤ c*(1-q) := by
  have hL₀ : 0 < L := by linarith only [hL.1]
  have hq₀ := hq.1
  have hu : 0 ≤ 1-q := sub_nonneg.mpr hq.2
  have he : kernel P q = ω P q*(1-q) := by unfold kernel ω; ring
  rw [he, D₂, D₂, ite_eq_right (show ¬ L ≤ 1/2 by linarith only [hL.1])]
  split
  · rename_i h
    linarith only [angle_radical hL hc hq h]
  · have hω : ω P q ≤ 1 := by
      unfold ω
      exact (mul_le_of_le_one_right (by norm_num [P] : 0 ≤ 1-1/P)
        (sub_le_self _ (rpow_nonneg hu P))).trans (by norm_num [P])
    have hc' : 0 ≤ c := by rcases hc with h|h <;> norm_num [h.2]
    have hd : q*(1/(L*q)-1-(1/L-1)) = (1-q)/L := by field_simp; ring
    rw [hd]
    linarith only [mul_le_mul_of_nonneg_right hω hu, le_div_self hu hL₀ hL.2, mul_nonneg hc' hu]

/-- The four-dimensional angle inequality, including q=1 and the switch L=4/5. -/
theorem angle {p L q : ℝ} (hp : p ∈ Ioc (1:ℝ) Cross.P) (hL : L ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Ioc (0:ℝ) 1) :
    kernel p q - q*(D₂ (L*q)-D₂ L) ≤ tol L*(1-q) := by
  have hk := kernel_mono hp.1 hp.2 (show q ∈ Icc (0:ℝ) 1 from ⟨hq.1.le,hq.2⟩)
  unfold tol
  split
  · rename_i h
    exact (sub_le_sub hk (mul_le_mul_of_nonneg_left
      (D₂_diff hL.1 h (by norm_num) hq) hq.1.le)).trans
      (angle_endpoint (by norm_num) (Or.inl (by norm_num)) hq)
  · exact (sub_le_sub hk (mul_le_mul_of_nonneg_left
      (D₂_diff hL.1 hL.2 le_rfl hq) hq.1.le)).trans
      (angle_endpoint (by norm_num) (Or.inr (by norm_num)) hq)

end JointEntropy.Grid.Quart
