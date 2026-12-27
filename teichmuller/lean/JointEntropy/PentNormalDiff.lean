import JointEntropy.PentNormalPrice
open Set Real Teichmuller
namespace JointEntropy.Grid.Pent
open Quart
variable {p v L q : ℝ}
theorem diff3 {R : ℝ} (hL : 0 < L) (hLR : L ≤ R) (hR : R ≤ 1)
    (hq : q ∈ Ioc (0:ℝ) 1) : D₃ (R*q)-D₃ R ≤ D₃ (L*q)-D₃ L := by
  have hr := hL.trans_le hLR
  have hq0 := hq.1
  have hi : L ∈ Ioc (0:ℝ) 1 := ⟨hL,hLR.trans hR⟩
  have hi' : R*q ∈ Ioc (0:ℝ) 1 := ⟨by positivity,(mul_le_of_le_one_right hr.le hq.2).trans hR⟩
  obtain ⟨a,ha,he⟩ := min3 (show R ∈ Ioc (0:ℝ) 1 from ⟨hr,hR⟩)
  obtain ⟨b,hb,hf⟩ := min3 (show L*q ∈ Ioc (0:ℝ) 1 from
    ⟨by positivity,(mul_le_of_le_one_right hL.le hq.2).trans hi.2⟩)
  have bound {v t : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
      D₃ v ≤ t/v+D₂ t-1 := by
    apply le_of_mul_le_mul_left _ hv.1
    rw [mul_sub,mul_add,mul_div_cancel₀ _ hv.1.ne']
    linarith only [step3 hv ht]
  rw [he,hf]
  rcases le_total (a*q) b with h|h
  · have hu : b/(R*q)+a/L ≤ a/R+b/(L*q) := by
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hLR)]
    linarith only [hu,bound hi ha,bound hi' hb]
  · have ha0 := ha.1
    have hb0 := hb.1
    have hba := (div_le_iff₀ hq0).mpr h
    have ht := D₂_diff (div_pos hb0 hq0) hba ha.2 hq
    rw [div_mul_cancel₀ _ hq0.ne'] at ht
    have h1 := bound hi (show b/q ∈ Ioc (0:ℝ) 1 from ⟨by positivity,hba.trans ha.2⟩)
    have h2 := bound hi' (show a*q ∈ Ioc (0:ℝ) 1 from
      ⟨by positivity,(mul_le_of_le_one_right ha0.le hq.2).trans ha.2⟩)
    rw [show b/q/L = b/(L*q) by field_simp] at h1
    rw [show a*q/(R*q) = a/R by field_simp] at h2
    linarith only [h1,h2,ht]

theorem cube_bound (hv : 0 < v) : 3*(2/v)^(1/(3:ℝ))-4 ≤ D₃ v := by
  rw [D₃]; split
  · exact le_rfl
  · have h := mean3 (show 0 < √(1/v) by positivity) (show 0 < √(1/v) by positivity)
      (by norm_num : (0:ℝ)<2) (show 0 < (2/v)^(1/(3:ℝ)) by positivity)
      (by rw [cube (by positivity),← sq,sq_sqrt (by positivity)];ring)
    linarith only [h]

theorem pi₃_le {d m : ℕ} [NeZero m] (A : Set (Cell (d+1) m)) (i : Fin (d+1)) :
    pi₃ A i ≤ pi₂ A i := by
  rw [pi₃,pi₂,pi₀_slices,pi₀_slices]
  refine Finset.sum_le_sum fun y _ => ?_
  generalize slices A i y = X
  rcases (frac_mem X).1.eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  · have hf : frac X ∈ Ioc (0:ℝ) 1 := ⟨h,(frac_mem X).2⟩
    linarith only [step3 hf hf]

end JointEntropy.Grid.Pent
