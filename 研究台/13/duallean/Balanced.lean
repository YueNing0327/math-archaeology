/-
SPDX-License-Identifier: Apache-2.0
The finite-dimensional intercept minimization in (3). Compactness is obtained
by subtracting the largest coordinate, not by assuming a balanced solution.
-/
import EdgeValues

open Finset Filter MeasureTheory RankRead RankRead.Law SoftPrice
open scoped Topology
noncomputable section
namespace DualClock
variable {n : ℕ} [NeZero n]

theorem ceiling_diff (z y : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ceiling z s ≤ ceiling y s + ∑ i, |z i-y i| := by
  apply (support_iff _ hs _).mpr
  intro C _ _ m _
  have h := (le_abs_self _).trans (abs_mean m.marginal (fun i => z i-y i))
  rw [E_sub] at h
  linarith only [h,m.clock_upper y s]

theorem ceiling_continuous {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun z : Fin n → ℝ => ceiling z s) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc : Continuous (fun y : Fin n → ℝ => ∑ i, |y i - z i|) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).abs
  have hd : Tendsto (fun y : Fin n → ℝ => ∑ i, |y i - z i|) (𝓝 z) (𝓝 0) := by
    simpa using hc.tendsto z
  have hh := (tendsto_const_nhds (x := ceiling z s)).add hd
  have hl := (tendsto_const_nhds (x := ceiling z s)).sub hd
  rw [add_zero] at hh
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh ?_ (fun y => ceiling_diff y z hs)
  intro y
  have he : (∑ i, |z i-y i|) = ∑ i, |y i-z i| := sum_congr rfl fun _ _ => abs_sub_comm _ _
  have hu := ceiling_diff z y hs
  rw [he] at hu
  exact sub_le_iff_le_add.mpr hu

def centered (p : Law (Fin n)) (s : ℝ) (z : Fin n → ℝ) :=
  ceiling z s - p.E z - p.H

def Fp (p : Law (Fin n)) (s : ℝ) := sInf (Set.range (centered p s))

def Jp (p : Law (Fin n)) (v : ℝ) :=
  sSup {u | ∃ s : ℝ, 0 ≤ s ∧ s*v - Fp p s = u}

variable (p : Law (Fin n))

theorem Fp_le (s : ℝ) (z : Fin n → ℝ) : Fp p s ≤ centered p s z := by
  have hb : BddBelow (Set.range (centered p s)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,rfl⟩
    unfold centered
    linarith only [lower_clock p y s]
  exact csInf_le hb (Set.mem_range_self _)

theorem recenter (z : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    centered p s (fun i => z i-b) ≤ centered p s z := by
  have h : ceiling (fun i => z i-b) s ≤ ceiling z s - b := by
    apply (support_iff _ hs _).mpr
    intro C _ _ m _
    rw [E_sub,E_const]
    linarith only [m.clock_upper z s]
  rw [centered,centered,E_sub,E_const]
  linarith only [h]

theorem intercept (hp : ∀ i, 0 < p.mass i) {s : ℝ} (hs : 0 ≤ s) :
    ∃ z : Fin n → ℝ, centered p s z = Fp p s := by
  let B := ceiling (0 : Fin n → ℝ) s
  have hB : 0 ≤ B := by
    have h := lower_clock p 0 s
    have he : p.E 0 = 0 := by simp [E]
    rw [he,zero_add] at h
    exact p.H_nonneg.trans h
  let K := Set.univ.pi (fun i => Set.Icc (-B/p.mass i) 0)
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have h0 : (0 : Fin n → ℝ) ∈ K :=
    fun i _ => ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB) (p.nonneg i),le_rfl⟩
  have he : Continuous p.E :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hc : Continuous (centered p s) :=
    ((ceiling_continuous hs).sub he).sub continuous_const
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn ⟨0,h0⟩ hc.continuousOn
  refine ⟨z,le_antisymm ?_ (Fp_le p _ _)⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  rcases le_total (centered p s 0) (centered p s y) with h|h
  · exact (hmin h0).trans h
  obtain ⟨j,_,hj⟩ := exists_max_image univ y univ_nonempty
  refine le_trans (hmin (a := fun i => y i-y j) ?_) (recenter p y hs _)
  intro i _
  refine ⟨?_,sub_nonpos.mpr (hj _ (mem_univ i))⟩
  have hlow : y j ≤ ceiling y s := by
    simpa only [sure_E,sure_H,add_zero] using lower_clock (sure j) y s
  have hterm : p.mass i * (y j-y i) ≤ p.E (fun k => y j-y k) :=
    single_le_sum (f := fun k => p.mass k*(y j-y k))
      (fun k _ => mul_nonneg (p.nonneg _) (sub_nonneg.mpr (hj _ (mem_univ k)))) (mem_univ i)
  rw [E_sub,E_const] at hterm
  unfold centered at h
  rw [show p.E 0 = 0 by simp [E]] at h
  apply (div_le_iff₀ (hp i)).mpr
  unfold B
  linarith only [hterm,hlow,h]

theorem center_scale (z : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    centered p s z = s*centered p s⁻¹ (fun x => z x / s) + (s-1)*p.H := by
  have he : s * p.E (fun i => z i / s) = p.E z := by
    rw [← E_mul]
    exact p.E_congr fun _ => mul_div_cancel₀ _ hs.ne'
  rw [centered,centered,reciprocal _ hs,mul_sub,mul_sub,he]
  ring

theorem Fp_reciprocal (hp : ∀ i, 0 < p.mass i) {s : ℝ} (hs : 0 < s) :
    Fp p s = s * Fp p s⁻¹ + (s-1)*p.H := by
  obtain ⟨z,hz⟩ := intercept p hp hs.le
  obtain ⟨y,hy⟩ := intercept p hp (inv_pos.mpr hs).le
  apply le_antisymm
  · refine (Fp_le p s (fun i => s*y i)).trans ?_
    rw [center_scale p _ hs]
    simp only [mul_div_cancel_left₀ _ hs.ne',hy,le_refl]
  · rw [← hz,center_scale p _ hs]
    exact add_le_add (mul_le_mul_of_nonneg_left (Fp_le p _ _) hs.le) le_rfl

theorem normalized_intercept (hp : ∀ i, 0 < p.mass i) {s : ℝ} (hs : 0 ≤ s) :
    ∃ z : Fin n → ℝ, ∑ i, z i = 0 ∧ centered p s z = Fp p s := by
  obtain ⟨z,hz⟩ := intercept p hp hs
  let b := (∑ i, z i) / n
  refine ⟨fun i => z i-b,?_,le_antisymm ((recenter p _ hs _).trans hz.le) (Fp_le _ _ _)⟩
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold b
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0),sub_self]

theorem balanced_mean {s : ℝ} {z : Fin n → ℝ} (he : centered p s z = Fp p s) (i : Fin n) :
    (∫ ω, (sigma (logits z s ω)).mass i ∂clock n) = p.mass i := by
  let a : Fin n → ℝ := fun j => if j = i then 1 else 0
  have hz : lineZ z a 0 = z := by funext j; simp [lineZ]
  have hm : IsLocalMin (fun u => centered p s (lineZ z a u)) 0 := by
    refine Eventually.of_forall fun u => ?_
    dsimp only
    rw [hz,he]
    exact Fp_le _ _ _
  have ht := tangent z a s 0
  simp only [mul_zero,add_zero,logits_zero,a,E_indicator] at ht
  have hl : HasDerivAt (fun u => p.E (lineZ z a u)) (p.mass i) 0 := by
    have hr (u) : p.E (lineZ z a u) = p.E z + u*p.mass i := by
      unfold lineZ a
      rw [E_add,E_mul,E_indicator]
    simp_rw [hr]
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (p.mass i)).const_add (p.E z)
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((ht.fun_sub hl).sub_const p.H))

end DualClock
