/-
SPDX-License-Identifier: Apache-2.0
The fixed-marginal frontier is its own order-reversing inverse. This identifies
both extrema with the Legendre function of the same balanced partition.
-/
import Balanced

open Finset Filter RankRead RankRead.Law
noncomputable section
namespace DualClock
variable {n : ℕ} [NeZero n] (p : Law (Fin n))

def lines (d : ℝ) := {b : ℝ | ∃ s : ℝ, 0 ≤ s ∧ s*d - Fp p s = b}

omit [NeZero n] in
theorem lines_ne (d : ℝ) : (lines p d).Nonempty := ⟨_,0,le_rfl,rfl⟩

theorem lines_bound {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) :
    p.H - frontier p d ∈ upperBounds (lines p d) := by
  rintro _ ⟨s,hs,rfl⟩
  have h : s*d - (p.H - frontier p d) ≤ Fp p s := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    unfold centered
    linarith only [frontier_le p hd hu z s]
  linarith only [h]

theorem line_le {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) {s : ℝ} (hs : 0 ≤ s) :
    s*d - Fp p s ≤ Jp p d :=
  le_csSup (show BddAbove (lines p d) from ⟨_,lines_bound p hd hu⟩) ⟨s,hs,rfl⟩

theorem saving_identity (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) :
    Jp p d = p.H - frontier p d := by
  refine le_antisymm (csSup_le (lines_ne p d) (lines_bound p hd hu)) ?_
  have h : p.H - Jp p d ≤ frontier p d := by
    apply (dual_all p hp hd hu).2
    rintro _ ⟨z,s,hs,rfl⟩
    have ht := Fp_le p s z
    unfold centered at ht
    linarith only [ht,line_le p hd hu hs]
  linarith only [h]

theorem Jp_strict (hp : ∀ i, 0 < p.mass i) : StrictMonoOn (Jp p) (Set.Icc 0 p.H) := by
  intro d hd e he h
  rw [saving_identity p hp hd.1 hd.2,saving_identity p hp he.1 he.2]
  exact sub_lt_sub_left (frontier_strict p hp hd he h) _

theorem Jp_maps (hp : ∀ i, 0 < p.mass i) :
    Set.MapsTo (Jp p) (Set.Icc 0 p.H) (Set.Icc 0 p.H) := by
  rintro d ⟨hd,hu⟩
  rw [saving_identity p hp hd hu]
  exact ⟨sub_nonneg.mpr (frontier_cap p hp hd hu),sub_le_self _ (frontier_nonneg p hd hu)⟩

/-- This is J_p inverse on its entire natural domain. -/
def inverseBudget (t : ℝ) := frontier p (p.H - t)

theorem inverse_spec (hp : ∀ i, 0 < p.mass i) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ p.H) :
    inverseBudget p t ∈ Set.Icc 0 p.H ∧ Jp p (inverseBudget p t) = t := by
  have hd := sub_nonneg.mpr hu
  have he := sub_le_self p.H ht
  have h₀ := frontier_nonneg p hd he
  have h₁ := frontier_cap p hp hd he
  refine ⟨⟨h₀,h₁⟩,?_⟩
  rw [inverseBudget,saving_identity p hp h₀ h₁,frontier_involution p hp hd he,sub_sub_cancel]

theorem Jp_bijective (hp : ∀ i, 0 < p.mass i) :
    Set.BijOn (Jp p) (Set.Icc 0 p.H) (Set.Icc 0 p.H) :=
  ⟨Jp_maps p hp,(Jp_strict p hp).injOn,fun _ ht => ⟨_,inverse_spec p hp ht.1 ht.2⟩⟩

theorem Jp_continuous (hp : ∀ i, 0 < p.mass i) :
    ContinuousOn (Jp p) (Set.Icc 0 p.H) := by
  let I := Set.Icc (0:ℝ) p.H
  let f := fun x : I => (⟨Jp p x.val,Jp_maps p hp x.property⟩ : I)
  have hm : Monotone f := fun x y h => (Jp_strict p hp).monotoneOn x.property y.property h
  have hs : Function.Surjective f := by
    intro t
    obtain ⟨x,hx,he⟩ := (Jp_bijective p hp).2.2 t.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp (hm.continuous_of_surjective hs))

def savings (d : ℝ) := (fun y => p.H-y) '' costs p d

def informationCosts (t : ℝ) : Set ℝ :=
  {y | ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n),
    m.positive ∧ m.marginal = p ∧ m.marginal.H - m.noise = t ∧ m.Hstar = y}

omit [NeZero n] in
theorem information_eq (t : ℝ) : informationCosts p t = costs p (p.H-t) := by
  ext y
  constructor
  · rintro ⟨C,hC,dC,m,hw,hp,ht,hb⟩
    rw [hp] at ht
    exact ⟨C,hC,dC,m,hw,hp,by linarith only [ht],hb⟩
  · rintro ⟨C,hC,dC,m,hw,hp,hd,hb⟩
    exact ⟨C,hC,dC,m,hw,hp,by rw [hp,hd,sub_sub_cancel],hb⟩

/-- Equation (4), both extrema, including the two endpoints. -/
theorem fixed_marginal_duality (hp : ∀ i, 0 < p.mass i) {d t : ℝ}
    (hd : d ∈ Set.Icc 0 p.H) (ht : t ∈ Set.Icc 0 p.H) :
    IsGLB (savings p d) (Jp p d) ∧ sInf (savings p d) = Jp p d ∧
    IsLUB (informationCosts p t) (inverseBudget p t) ∧
    sSup (informationCosts p t) = inverseBudget p t ∧ Jp p (inverseBudget p t) = t := by
  obtain ⟨y,hy,_⟩ := costs_positive p hd.1 hd.2
  have hl : IsGLB (savings p d) (Jp p d) := by
    rw [saving_identity p hp hd.1 hd.2]
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      exact sub_le_sub_left (le_csSup (costs_bounded p d) hx) _
    intro b hb
    have h : frontier p d ≤ p.H-b := by
      apply csSup_le (show (costs p d).Nonempty from ⟨y,hy⟩)
      intro x hx
      have hx' : b ≤ p.H-x := hb (Set.mem_image_of_mem _ hx)
      linarith only [hx']
    linarith only [h]
  obtain ⟨v,hv,_⟩ := costs_positive p (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1)
  rw [information_eq]
  exact ⟨hl,hl.csInf_eq ⟨_,Set.mem_image_of_mem _ hy⟩,isLUB_csSup ⟨v,hv⟩
    (costs_bounded _ _),rfl,(inverse_spec p hp ht.1 ht.2).2⟩

theorem finite_information_approximation (hp : ∀ i, 0 < p.mass i) {t ε : ℝ}
    (ht : t ∈ Set.Icc 0 p.H) (he : 0 < ε) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n),
      m.positive ∧ m.marginal = p ∧ m.marginal.H - m.noise = t ∧
      inverseBudget p t - ε < m.Hstar ∧ m.Hstar ≤ inverseBudget p t ∧
      Jp p (inverseBudget p t) = t := by
  obtain ⟨C,hC,dC,m,hw,hm,hd,hlo,hhi⟩ :=
    exact_approximation p (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1) he
  exact ⟨C,hC,dC,m,hw,hm,by rw [hm,hd,sub_sub_cancel],hlo,hhi,(inverse_spec p hp ht.1 ht.2).2⟩

end DualClock
