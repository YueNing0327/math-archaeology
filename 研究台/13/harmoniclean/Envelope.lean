/-
SPDX-License-Identifier: Apache-2.0
The exact harmonic envelope with strictly positive records. A single finite
Gibbs construction works for every sufficiently large alphabet.
-/
import Calibration

open Finset Filter RankRead RankRead.Law
noncomputable section
namespace HarmonicMenu

/-- Feasible deterministic entropies at a fixed minimum mutual information.
The record type ranges over all finite types; no common bound on the number
of records or labels is imposed. -/
def attainable (t : ℝ) : Set ℝ :=
  {y | ∃ (n : ℕ) (_ : NeZero n) (C : Type) (_ : Fintype C) (m : Model C n),
    m.positive ∧ m.F = t ∧ m.M = y}

theorem attainable_le {t y : ℝ} (hy : y ∈ attainable t) : y ≤ envelope t := by
  obtain ⟨_,_,_,_,m,hw,rfl,rfl⟩ := hy
  exact m.harmonic_upper hw

theorem unattainable {t : ℝ} (ht : 0 < t) : envelope t ∉ attainable t := by
  rintro ⟨_,_,_,_,m,hw,rfl,he⟩
  exact (m.harmonic_strict hw ht).ne he

theorem exact_approximation {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ a : Law (Fin n),
      (family a).F = t ∧ envelope t - ε < (family a).M ∧ (family a).M < envelope t := by
  let B := 2*t + Real.log (Z 2)
  have hb : 0 < B := add_pos_of_pos_of_nonneg (by positivity)
    (Real.log_nonneg (Z_one one_lt_two))
  let L := B/(t/2)
  have hl : 0 < L := by unfold L; positivity
  let δ := min (t/2) ((ε/2) / L)
  have hd : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N₁,hN₁⟩ := uniform_cost (t := t) hd
  obtain ⟨N₂,hN₂⟩ := uniform_partition ht.le (half_pos hε) L
  obtain ⟨N₃,hN₃⟩ := exists_nat_gt (Real.exp t)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  obtain ⟨hn₁,hn₂,hn₃⟩ := (show N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n by omega)
  have hn' : Real.exp t < n := hN₃.trans_le (by exact_mod_cast hn₃)
  have hnpos : 0 < n := by exact_mod_cast (Real.exp_pos t).trans hn'
  let : NeZero n := ⟨hnpos.ne'⟩
  have hlogn : t ≤ Real.log n := by
    simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos _) hn'.le)
  obtain ⟨l,hl0,he⟩ := calibrate (n := n) ht hlogn
  let a := sizes n hl0
  let p := thermal n l
  have hf : (family a).F = t := (budget_eq hl0).trans he
  have hp : a.E price = t := he
  have heq : profile a = p := profile_sizes _ hl0
  have hm : (family a).M = p.H := by rw [family_M,heq]
  have hsmall := hN₁ n hn₁ a hp.le
  rw [hp,heq] at hsmall
  have hclose := hsmall.trans_le (min_le_left _ _)
  have havg : t / 2 ≤ average p := by linarith only [hclose]
  have hcap : p.H ≤ B := by
    rw [← hm]
    have hu := (family a).finite_bound (family_pos _) (l := 2) (by norm_num)
    rw [hf] at hu
    exact hu.trans (add_le_add le_rfl
      (Real.log_le_log (part_pos hnpos _) (part_le_Z n one_lt_two)))
  have hle : l ≤ L := (le_div_iff₀ (half_pos ht)).mpr
    ((mul_le_mul_of_nonneg_left havg hl0).trans ((slope_cap l).trans hcap))
  have hgap : l * (t - average p) ≤ ε / 2 := by
    have hu : t - average p ≤ (ε/2)/L := hsmall.le.trans (min_le_right _ _)
    have hp' : 0 ≤ t - average p := by
      rw [← hp,← heq]
      exact (cost_bridge a).1
    exact (mul_le_mul_of_nonneg_right hle hp').trans
      (by rw [mul_comm]; exact (le_div_iff₀ hl).mp hu)
  have hv := hN₂ n hn₂ l ⟨hl0,hle⟩
  have hthermal : p.H = l * average p + Real.log (part n l) := thermal_entropy l
  refine ⟨a,hf,?_,?_⟩
  · linarith only [hm,hthermal,hgap,hv]
  · rw [← hf]
    exact (family a).harmonic_strict (family_pos a) (hf.symm ▸ ht)

theorem family_attainable {n : ℕ} [NeZero n] (a : Law (Fin n)) :
    (family a).M ∈ attainable (family a).F :=
  ⟨n,inferInstance,_,inferInstance,family a,family_pos _,rfl,rfl⟩

theorem zero_attainable : (0 : ℝ) ∈ attainable 0 := by
  let a := sizes 1 (le_refl (0 : ℝ))
  have hf : (family a).F = 0 := by
    rw [show (family a).F = budget 1 0 from budget_eq le_rfl,budget_zero]
    simp
  have hm := ((family a).common_of_zero (family_pos _) hf).2
  simpa only [hf,hm] using family_attainable a

theorem approach {t : ℝ} (ht : 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ attainable t, envelope t - ε < y := by
  rcases ht.eq_or_lt with he|hp
  · subst t
    exact ⟨0,zero_attainable,by rw [envelope_zero]; linarith only [hε]⟩
  obtain ⟨N,hN⟩ := exact_approximation hp hε
  obtain ⟨a,hf,hg,_⟩ := hN (N+1) (Nat.le_succ _)
  exact ⟨_,hf ▸ family_attainable a,hg⟩

/-- Equation (1), with exact budget and no satisfaction up to a slack term. -/
theorem harmonic_envelope {t : ℝ} (ht : 0 ≤ t) :
    IsLUB (attainable t) (envelope t) ∧ sSup (attainable t) = envelope t := by
  have h : IsLUB (attainable t) (envelope t) := by
    refine ⟨fun _ hy => attainable_le hy,?_⟩
    intro z hz
    by_contra! hlt
    obtain ⟨y,hy,hg⟩ := approach ht (sub_pos.mpr hlt)
    rw [sub_sub_cancel] at hg
    exact hg.not_ge (hz hy)
  obtain ⟨y,hy,_⟩ := approach ht one_pos
  exact ⟨h,h.csSup_eq ⟨y,hy⟩⟩

end HarmonicMenu
