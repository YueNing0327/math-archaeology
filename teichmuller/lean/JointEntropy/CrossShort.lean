import JointEntropy.CrossSmall
import JointEntropy.CrossHeight
import JointEntropy.CrossFloor
import JointEntropy.CrossGap
import Mathlib.Analysis.Convex.Jensen

/-! min-coordinate.md §4. The variable c is a position, not a
second normalization. Only the remaining gap cost is nonlinear in c. -/
noncomputable section
open Set MeasureTheory
namespace JointEntropy.Cross

def shortCost (b s z u m v e c : ℝ) :=
  (z-u)*ω P s-z+(∫ y in (m+(z-u))..c, gap b y)-(m-u)*Q s +
    (1-v-c)*(H (rate b) (v+e)-rate b*e) - (v+e)*(G b s+rate b*(c-m))

variable {b s z u m v e c : ℝ}

private theorem rate_pos (b : ℝ) : 0 < rate b := by unfold rate; split <;> norm_num

private theorem omega_upper (hs : s ∈ Ioc (0:ℝ) 1) : ω P s ≤ γ := by
  rw [ω, show 1-1/P = γ by norm_num [P,γ]]
  exact mul_le_of_le_one_right (by norm_num [γ])
    (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))

private theorem short_convex (hb : 0 < b) (s z u m v e : ℝ) :
    ConvexOn ℝ univ (fun c => shortCost b s z u m v e c + 0.70*min z b) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a d ha hd had
  have hi := (gap_convex hb (m+(z-u))).2 hx hy ha hd had
  have he := congrArg (fun q => q*((z-u)*ω P s-z-(m-u)*Q s +
    (1-v)*(H (rate b) (v+e)-rate b*e)-(v+e)*(G b s-rate b*m)+0.70*min z b)) had
  simp only [smul_eq_mul, shortCost] at hi ⊢
  linarith only [hi,he]

/-- Complete the square with e constrained to be nonnegative. -/
private theorem excess {l x h : ℝ} (hl : 0 < l) (he : 0 ≤ e) :
    (x+e)*(h-l*e) ≤ T l h x := by
  let w := max 0 (h/l-x)
  have hw : h-l*x ≤ l*w := by
    have h₀ := mul_le_mul_of_nonneg_left (le_max_right 0 (h/l-x)) hl.le
    rw [mul_sub, mul_div_cancel₀ _ hl.ne'] at h₀
    exact h₀
  change _ ≤ x*h+l/4*w^2
  linarith only [mul_le_mul_of_nonneg_left hw he, mul_nonneg hl.le (sq_nonneg (w-2*e))]

private theorem low_cost (hum : u ≤ m) (hu : 0 ≤ u) (s : ℝ) :
    m*U s ≤ 0.30*u+(m-u)*Q s := by
  have h₁ : U s ≤ 0.30 := min_le_left _ _
  have h₂ : U s ≤ Q s := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_left h₁ hu,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hum)]

private theorem left_end (high : High) (hb : b ∈ Ioc (0:ℝ) 0.71)
    (hs : s ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) z) (hum : u ≤ m)
    (hv : 0 ≤ v) (he : 0 ≤ e) (hsum : s = m+v+e) :
    shortCost b s z u m v e (m+(z-u)) + 0.70*min z b ≤ 0.85*b := by
  let d := min (z-u) b
  have hd : d ∈ Icc (0:ℝ) b :=
    ⟨le_min (sub_nonneg.mpr hu.2) hb.1.le, min_le_right _ _⟩
  have ha : v+e ∈ Icc (0:ℝ) s :=
    ⟨add_nonneg hv he, by linarith only [hsum,hum,hu.1]⟩
  have hr : rate b = 1 ∨ rate b = 0.83 := by unfold rate; split <;> simp
  have hH := (h_basic hr (show v+e ∈ Icc (0:ℝ) 1 from ⟨ha.1,ha.2.trans hs.2⟩)).1
  have ht : min z b ≤ u+d := by
    unfold d
    rw [← min_add_add_left]
    exact le_min (by linarith only [min_le_left z b]) (by linarith only [min_le_right z b,hu.1])
  have hclip : 0 ≤ (z-u-d)*(1-ω P s+H (rate b) (v+e)+rate b*v) := by
    have hw := (omega_upper hs).trans (by norm_num [γ] : γ ≤ 1)
    exact mul_nonneg (sub_nonneg.mpr (min_le_left _ _))
      (add_nonneg (add_nonneg (sub_nonneg.mpr hw) hH) (mul_nonneg (rate_pos b).le hv))
  have hbill := high hb hs ha hd
  have hx := excess (x := 1-s-d) (h := H (rate b) (v+e)) (rate_pos b) he
  rw [show 1-s-d+e = 1-v-m-d by linarith only [hsum]] at hx
  rw [bill, show s-(v+e) = m by linarith only [hsum]] at hbill
  rw [shortCost, intervalIntegral.integral_same]
  linarith only [ht,hclip,hbill,hx,low_cost hum hu.1 s]

private theorem right_end (hb : b ∈ Ioc (0:ℝ) 0.71) (hs : s ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) z) (hum : u ≤ m)
    (hv : 0 ≤ v) (he : 0 ≤ e) (hpos : m+(z-u) ≤ 1-v) :
    shortCost b s z u m v e (1-v) + 0.70*min z b ≤ 0.85*b := by
  have h₀ : 0 ≤ m+(z-u) := add_nonneg (hu.1.trans hum) (sub_nonneg.mpr hu.2)
  have hgap : (∫ y in (m+(z-u))..(1-v), gap b y) ≤ 0.19*b := by
    rw [intervalIntegral.integral_of_le hpos, integral_Ioc_eq_integral_Ioo]
    refine le_trans ?_ (gap_bound hb)
    have hgi : IntegrableOn (gap b) (Ioo (0:ℝ) 1) :=
      (gap_continuous b).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact setIntegral_mono_set hgi (.of_forall fun _ => le_max_left _ _)
      (.of_forall fun _ hy => Ioo_subset_Ioo h₀ (sub_le_self _ hv) hy)
  have hQ : 0 ≤ Q s :=
    (le_trans (by unfold floorU; positivity) (floor_le_U hs)).trans (min_le_right _ _)
  have hG : 0 ≤ (v+e)*(G b s+rate b*(1-v-m)) :=
    mul_nonneg (add_nonneg hv he) (add_nonneg (G_nonneg hb.1 hs)
      (mul_nonneg (rate_pos b).le (by linarith only [hpos,hu.2])))
  have hw := mul_le_mul_of_nonneg_left (omega_upper hs) (sub_nonneg.mpr hu.2)
  unfold γ at hw
  rw [shortCost, sub_self, zero_mul]
  linarith only [hgap, hG, mul_nonneg (sub_nonneg.mpr hum) hQ, hw, hu.1, hz.1,
    min_le_left z b, min_le_right z b, hb.1]

theorem short_end (high : High) {b s z u m v e c : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 0.71) (hs : s ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) z) (hum : u ≤ m)
    (hv : 0 ≤ v) (he : 0 ≤ e) (hsum : s=m+v+e) (hc : c ∈ Icc (m+(z-u)) (1-v)) :
    shortCost b s z u m v e c + 0.70*min z b ≤ 0.85*b := by
  refine ((short_convex hb.1 s z u m v e).le_max_of_mem_Icc
    (mem_univ _) (mem_univ _) hc).trans (max_le ?_ ?_)
  · exact left_end high hb hs hu hum hv he hsum
  · exact right_end hb hs hz hu hum hv he (hc.1.trans hc.2)

end JointEntropy.Cross
end
