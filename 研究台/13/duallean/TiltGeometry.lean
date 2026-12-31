/-
SPDX-License-Identifier: Apache-2.0
Pythagorean identity at a balanced intercept, without implicit differentiation.
Strictness follows from the same two-coordinate spread as the finite bound.
-/
import StrictGap

open Finset MeasureTheory RankRead RankRead.Law Filter
open scoped Topology
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n]

def tiltMean (z : Fin n → ℝ) (s : ℝ) :=
  ∫ ω, (sigma (logits z s ω)).E (G ω) ∂clock n

theorem ceiling_deriv (z : Fin n → ℝ) (s : ℝ) :
    HasDerivAt (ceiling z) (tiltMean z s) s := by
  have h := tangent z 0 s 1
  have he : ∀ u, lineZ z 0 u = z := fun u => by funext i; simp [lineZ]
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [he,mul_one,zero_add,add_zero,logits_one,tiltMean] using h

theorem tilt_integrable (z : Fin n → ℝ) (s : ℝ) :
    Integrable (fun ω => (sigma (logits z s ω)).E (G ω)) (clock n) := by
  have hc : Continuous (fun ω => (sigma (logits z s ω)).E (G ω)) :=
    continuous_finsetSum (f := fun i ω => (sigma (logits z s ω)).mass i * G ω i)
      _ fun i _ => ((sigma_continuous i).comp (logits_continuous _ _)).mul
        ((continuous_apply i).sub continuous_const)
  have hi : Integrable (fun ω => ∑ i, |G ω i|) (clock n) :=
    integrable_finsetSum _ fun i _ => (G_int i).abs
  exact hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact abs_mean _ _)

theorem sigma_integrable (z : Fin n → ℝ) (s : ℝ) (i : Fin n) :
    Integrable (fun ω => (sigma (logits z s ω)).mass i) (clock n) := by
  have hc := (sigma_continuous i).comp (logits_continuous z s)
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall fun ω => ?_
  let q := sigma (logits z s ω)
  change ‖q.mass i‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (q.nonneg _)]
  exact (single_le_sum (fun x _ => q.nonneg x) (mem_univ _)).trans q.total.le

def divergenceField (z : Fin n → ℝ) (s : ℝ) (y : Fin n → ℝ) (u : ℝ) (ω : Sample n) :=
  kl (sigma (logits z s ω)) (logits y u ω)

theorem point_remainder (z y : Fin n → ℝ) (s u : ℝ) (ω : Sample n) :
    divergenceField z s y u ω =
      psi (logits y u ω) - psi (logits z s ω) -
      (sigma (logits z s ω)).E (fun i => y i-z i) -
      (u-s)*(sigma (logits z s ω)).E (G ω) := by
  have h := reward_identity y u (sigma (logits z s ω)) ω
  have h' := reward_sigma z s ω
  unfold reward at h h'
  rw [divergenceField,E_sub]
  linarith only [h,h']

theorem integrated_remainder (p : Law (Fin n)) {z : Fin n → ℝ} {s : ℝ}
    (hz : centered p s z = Fp p s) (y : Fin n → ℝ) (u : ℝ) :
    Integrable (divergenceField z s y u) (clock n) ∧
    (∫ ω, divergenceField z s y u ω ∂clock n) =
      centered p u y - Fp p s - (u-s)*tiltMean z s := by
  let a := fun i => y i - z i
  let g := fun ω => (sigma (logits z s ω)).E a
  have hi (i) (_ : i ∈ univ) :
      Integrable (fun ω => (sigma (logits z s ω)).mass i * a i) (clock n) :=
    (sigma_integrable z s i).mul_const _
  have hg : Integrable g (clock n) := integrable_finsetSum _ hi
  have he : (∫ ω, g ω ∂clock n) = p.E y - p.E z := by
    unfold g E
    rw [integral_finsetSum _ hi]
    simp only [integral_mul_const,balanced_mean p hz]
    simp only [a,mul_sub,sum_sub_distrib]
  have hfg : Integrable (fun ω => psi (logits y u ω) - psi (logits z s ω)) (clock n) :=
    (psi_integrable y u).sub (psi_integrable z s)
  have hfg' : Integrable (fun ω => psi (logits y u ω) - psi (logits z s ω) - g ω) (clock n) :=
    hfg.sub hg
  have ht := (tilt_integrable z s).const_mul (u-s)
  have hfun : divergenceField z s y u = fun ω => psi (logits y u ω) -
      psi (logits z s ω) - g ω - (u-s)*(sigma (logits z s ω)).E (G ω) :=
    funext (point_remainder z y s u)
  rw [hfun]
  refine ⟨(hfg.sub hg).sub ht,?_⟩
  dsimp only
  rw [integral_sub hfg' ht,integral_sub hfg hg,
    integral_sub (psi_integrable y u) (psi_integrable z s),integral_const_mul,he,← hz]
  unfold centered ceiling tiltMean
  ring

theorem slope_bound (p : Law (Fin n)) {z : Fin n → ℝ} {s : ℝ}
    (hz : centered p s z = Fp p s) (u : ℝ) :
    Fp p s + (u-s)*tiltMean z s ≤ Fp p u := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  have he := (integrated_remainder p hz y u).2
  have hg : 0 ≤ ∫ ω, divergenceField z s y u ω ∂clock n :=
    integral_nonneg fun _ => kl_nonneg _ _
  linarith only [he,hg]

theorem zero_tilt_gap {p : Law (Fin n)} {z y : Fin n → ℝ} {s u : ℝ}
    (hz : centered p s z = Fp p s) (hy : centered p u y = Fp p u)
    (he : Fp p s + (u-s)*tiltMean z s = Fp p u) :
    ∀ᵐ ω ∂clock n, sigma (logits z s ω) = sigma (logits y u ω) := by
  obtain ⟨hi,hg⟩ := integrated_remainder p hz y u
  have h : (∫ ω, divergenceField z s y u ω ∂clock n) = 0 := by linarith only [he,hg,hy]
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => kl_nonneg _ _) hi).mp h
  exact ha.mono fun _ hω => (kl_zero _ _).mp hω

theorem strict_slope (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i) (hH : 0 < p.H)
    {z : Fin n → ℝ} {s u : ℝ} (hz : centered p s z = Fp p s)
    (hu : 0 ≤ u) (hne : s ≠ u) :
    Fp p s + (u-s)*tiltMean z s < Fp p u := by
  refine lt_of_le_of_ne (slope_bound p hz u) ?_
  intro he
  obtain ⟨y,hy⟩ := intercept p hp hu
  have ha := zero_tilt_gap hz hy he
  obtain ⟨i,j,hij⟩ := two_labels hH
  have hn (i j : Fin n) (hij : i ≠ j) (hpos : 0 < u-s) : False := by
    obtain ⟨ω,hω,hw⟩ := clock_spread hij (((z i-z j)-(y i-y j))/(u-s)) ha
    have hd := log_ratio z s ω i j
    rw [hw,log_ratio] at hd
    linarith only [(div_lt_iff₀ hpos).mp hω,hd]
  rcases lt_or_gt_of_ne hne with h|h
  · exact hn i j hij (sub_pos.mpr h)
  · obtain ⟨ω,hω,hw⟩ := clock_spread hij (((y i-y j)-(z i-z j))/(s-u)) ha
    have hd := log_ratio z s ω i j
    rw [hw,log_ratio] at hd
    linarith only [(div_lt_iff₀ (sub_pos.mpr h)).mp hω,hd]

theorem intercept_shift {p : Law (Fin n)} {z y : Fin n → ℝ} {s : ℝ}
    (hz : centered p s z = Fp p s) (hy : centered p s y = Fp p s) :
    ∃ a : ℝ, ∀ i, z i = y i + a := by
  obtain ⟨ω,hω⟩ := (zero_tilt_gap hz hy (by ring)).exists
  refine ⟨z 0-y 0,fun i => ?_⟩
  have h := log_ratio z s ω i 0
  rw [hω,log_ratio] at h
  linarith only [h]

theorem normalized_unique {p : Law (Fin n)} {z y : Fin n → ℝ} {s : ℝ}
    (hz : centered p s z = Fp p s) (hy : centered p s y = Fp p s)
    (hz' : ∑ i, z i = 0) (hy' : ∑ i, y i = 0) : z = y := by
  obtain ⟨a,ha⟩ := intercept_shift hz hy
  have h : ∑ i, z i = ∑ i, (y i + a) := sum_congr rfl (fun i _ => ha i)
  rw [sum_add_distrib,hz',hy',zero_add,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have he := (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast NeZero.ne n)
  exact funext fun i => by rw [ha,he,add_zero]

end DualClock
