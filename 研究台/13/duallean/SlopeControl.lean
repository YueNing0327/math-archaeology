/-
SPDX-License-Identifier: Apache-2.0
Pass to the unrestricted frontier without commuting a limit and a supremum.
A compact-cover argument controls all finite-alphabet slopes simultaneously.
-/
import GlobalInverse

open Filter Finset RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace DualClock

theorem Λ_scale (n : ℕ) [NeZero n] {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    s * Λ n r ≤ r * Λ n s := by
  rcases (hr.trans hrs).eq_or_lt with hz|hs
  · have he := le_antisymm (hrs.trans hz.ge) hr
    rw [← hz,he,zero_mul]
  have h : Λ n r ≤ r * Λ n s / s := by
    rw [Λ,sub_le_iff_le_add]
    refine (support_iff _ hr _).mpr ?_
    intro C _ _ m _
    have he := m.level_upper s
    have hu := entropy_cap m.marginal
    have hM : m.Hstar ≤ Real.log n := m.Hstar_cap.trans hu
    have hh : s*(m.Hstar + r*m.noise - Real.log n) ≤ r * Λ n s := by
      linarith only [mul_nonneg (sub_nonneg.mpr hrs) (sub_nonneg.mpr hM),
        mul_le_mul_of_nonneg_left (he.trans (add_le_add hu le_rfl)) hr]
    have hzero : m.marginal.E 0 = 0 := by simp [E]
    rw [hzero,zero_add,← sub_le_iff_le_add]
    exact (le_div_iff₀' hs).mpr hh
  exact (le_div_iff₀' hs).mp h

theorem Λ_mono (n : ℕ) [NeZero n] {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    Λ n r ≤ Λ n s :=
  (mul_le_mul_iff_right₀ hr).mp ((mul_le_mul_of_nonneg_right hrs (Λ_nonneg n r)).trans
    (Λ_scale n hr.le hrs))

theorem local_budget {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hvb : v < boundary t)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ᶠ n : ℕ in atTop, ∀ y ∈ U, y*v - Λ (n+1) y ≤ t := by
  rcases hx.eq_or_lt with h0|hp
  · subst x
    refine ⟨{y | y*v < t},isOpen_lt (continuous_id.mul continuous_const) continuous_const,
      by simpa using ht,Eventually.of_forall fun n y hy => ?_⟩
    exact (sub_le_self _ (Λ_nonneg _ _)).trans (le_of_lt hy)
  have hb := boundary_pos ht
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_iff₀ hb).mpr
    (show x*v < x*boundary t from mul_lt_mul_of_pos_left hvb hp))
  have hq₀ := (div_nonneg (mul_nonneg hp.le hv) hb.le).trans_lt hq
  have hq₁ := hq'.trans hx'
  have h := (le_div_iff₀' hq₀).mp (boundary_le ht.le hq₀ hq₁)
  have hxq : x*v - t < Λinf q := by linarith only [h,(div_lt_iff₀ hb).mp hq]
  obtain ⟨a,ha,ha'⟩ := exists_between hxq
  refine ⟨Set.Ioi q ∩ {y | y*v < t+a},isOpen_Ioi.inter
    (isOpen_lt (continuous_id.mul continuous_const) continuous_const),
    ⟨hq',show x*v < t+a by linarith only [ha]⟩,?_⟩
  filter_upwards [eventually_large hq₀ hq₁ ha'] with n hn
  rintro y ⟨h₁,h₂⟩
  have hle := Λ_mono (n+1) hq₀ (le_of_lt h₁)
  change y*v < t + a at h₂
  linarith only [h₂,hle,hn]

theorem slope_control {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hvb : v < boundary t) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s*v - Λ (n+1) s ≤ t := by
  have hl : ∀ᶠ r in 𝓝[<] (1:ℝ), 0 < r := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  obtain ⟨r,⟨hr,hr'⟩,hg⟩ := ((hl.and self_mem_nhdsWithin).and
    (Λinf_large.eventually (eventually_gt_atTop v))).exists
  let I := {U : Set ℝ // IsOpen U ∧
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ U, y*v - Λ (n+1) y ≤ t}
  have hcover : Set.Icc 0 r ⊆ ⋃ i : I, i.val := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨U,hU,hi,hN⟩ := local_budget ht hv hvb hx (hx'.trans_lt hr')
    exact Set.mem_iUnion.mpr ⟨⟨U,hU,hN⟩,hi⟩
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover (fun i : I => i.val)
    (fun i => i.property.1) hcover
  have hu : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ y ∈ i.val, y*v - Λ (n+1) y ≤ t :=
    (eventually_all_finite S.finite_toSet).mpr (fun i _ => i.property.2)
  filter_upwards [hu,eventually_large hr hr' hg] with n hn hvn
  intro s hs
  rcases le_total s r with hsr|hrs
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hS (show s ∈ Set.Icc 0 r from ⟨hs,hsr⟩))
    obtain ⟨hm,he⟩ := Set.mem_iUnion.mp hi
    exact hn _ hm s he
  · have hb : r*v ≤ Λ (n+1) r :=
      (mul_le_of_le_one_left hv (show r < 1 from hr').le).trans hvn.le
    have hle := (mul_le_mul_of_nonneg_left hb hs).trans (Λ_scale (n+1) hr.le hrs)
    have hv' : s*v ≤ Λ (n+1) s := (mul_le_mul_iff_right₀ hr).mp
      (by rwa [mul_left_comm] at hle)
    exact (sub_nonpos.mpr hv').trans ht.le

theorem eventual_inverse {t v : ℝ} (ht : 0 < t) (hv : 0 ≤ v) (hvb : v < boundary t) :
    ∀ᶠ n : ℕ in atTop, t ≤ (uniformLaw (n+1)).H ∧ v ≤ inverseBudget (uniformLaw (n+1)) t := by
  have hlog : Tendsto (fun n : ℕ => (uniformLaw (n+1)).H) atTop atTop := by
    simp only [uniform_entropy]
    exact Real.tendsto_log_atTop.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  filter_upwards [slope_control ht hv hvb,hlog.eventually (eventually_ge_atTop t),
    hlog.eventually (eventually_ge_atTop v)] with n h hn hn'
  have he := inverse_spec (uniformLaw (n+1)) uniform_pos ht.le hn
  refine ⟨hn,((Jp_strict _ uniform_pos).le_iff_le ⟨hv,hn'⟩ he.1).mp ?_⟩
  rw [he.2]
  apply csSup_le (lines_ne _ _)
  rintro _ ⟨s,hs,rfl⟩
  rw [Fp_uniform]
  exact h s hs

end DualClock
