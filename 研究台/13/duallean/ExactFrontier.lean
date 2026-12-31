/-
SPDX-License-Identifier: Apache-2.0
At fixed positive p and exact d < H(p), separation gives a supporting
intercept and slope. Together with the continuous support function this
proves strong duality and finite approximation without differentiating z_s.
-/
import BoundaryRegion

open Finset RankRead RankRead.Law Filter
open scoped Topology
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n]

def costs (p : Law (Fin n)) (d : ℝ) : Set ℝ :=
  {y | ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n),
    m.positive ∧ m.marginal = p ∧ m.noise = d ∧ m.Hstar = y}

def frontier (p : Law (Fin n)) (d : ℝ) := sSup (costs p d)

def dualValues (p : Law (Fin n)) (d : ℝ) : Set ℝ :=
  {b | ∃ (z : Fin n → ℝ) (s : ℝ), 0 ≤ s ∧ ceiling z s - p.E z - s*d = b}

omit [NeZero n] in
theorem costs_positive (p : Law (Fin n)) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H) :
    ∃ y ∈ costs p d, 0 ≤ y := by
  obtain ⟨D,hD,dD,q,hq,hm,he,hb⟩ := (constant p).refine_certificate hd
    (hu.trans (constant_noise _).ge) (test_zero _)
  exact ⟨q.Hstar,⟨D,hD,dD,q,hq,hm.trans (constant_marginal p),he,rfl⟩,
    (constant_zero p).ge.trans hb⟩

theorem costs_bounded (p : Law (Fin n)) (d : ℝ) : BddAbove (costs p d) := by
  refine ⟨ceiling (n := n) 0 0,?_⟩
  rintro _ ⟨_,_,_,m,_,_,_,rfl⟩
  simpa [E] using m.clock_upper 0 0

theorem frontier_le (p : Law (Fin n)) {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H)
    (z : Fin n → ℝ) (s : ℝ) :
    frontier p d ≤ ceiling z s - p.E z - s*d := by
  obtain ⟨y,hy,_⟩ := costs_positive p hd hu
  apply csSup_le (show (costs p d).Nonempty from ⟨y,hy⟩)
  rintro _ ⟨_,_,_,m,_,hp,he,rfl⟩
  have h := m.clock_upper z s
  rw [hp,he] at h
  linarith only [h]

theorem achieved_le {p : Law (Fin n)} {d b : ℝ} (h : Achieves p d b) : b ≤ frontier p d := by
  obtain ⟨D,hD,dD,q,hq,hp,he,hb⟩ := h
  exact hb.trans (le_csSup (costs_bounded _ _) ⟨D,hD,dD,q,hq,hp,he,rfl⟩)

theorem top_boundary (p : Law (Fin n)) {d : ℝ} (hd : 0 ≤ d) :
    (p.mass,d,frontier p d) ∉ interior (region n) := by
  intro h
  let B := frontier p d
  have ht : Continuous (fun b : ℝ => (p.mass,d,b)) := by fun_prop
  have he : ∀ᶠ b in 𝓝[>] B, (p.mass,d,b) ∈ region n :=
    (ht.continuousAt.eventually (mem_interior_iff_mem_nhds.mp h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b,hb,hb'⟩ := (he.and self_mem_nhdsWithin).exists
  exact (show B < b from hb').not_ge (achieved_le (region_realize p hd hb))

def field (L : Coordinates n →L[ℝ] ℝ) (i : Fin n) := L (Pi.single i 1,0,0)
def slope (L : Coordinates n →L[ℝ] ℝ) := L (0,1,0)
def height (L : Coordinates n →L[ℝ] ℝ) := L (0,0,1)

omit [NeZero n] in
theorem decode_field (L : Coordinates n →L[ℝ] ℝ) (p : Law (Fin n)) (d b : ℝ) :
    L (p.mass,d,b) = p.E (field L) + d*slope L + b*height L := by
  have he : (p.mass,d,b) = (∑ i, p.mass i • ((Pi.single i 1,0,0) : Coordinates n)) +
      d • (0,1,0) + b • (0,0,1) := by
    apply Prod.ext
    · funext i
      simp [Prod.fst_sum,Pi.single_apply,Finset.sum_apply]
    · simp [Prod.snd_sum,Prod.smul_mk]
  rw [he,map_add,map_add]
  simp only [map_sum,map_smul,smul_eq_mul,slope,height,field,E]

theorem support_coefficients (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i) {d : ℝ}
    (hd : 0 ≤ d) (hu : d < p.H) :
    ∃ L : Coordinates n →L[ℝ] ℝ, 0 < height L ∧ 0 ≤ slope L ∧
      ∀ a ∈ region n, L a ≤ L (p.mass,d,frontier p d) := by
  let B := frontier p d
  have hi := region_interior p hp hu
  obtain ⟨L,hL,hmax⟩ := geometric_hahn_banach_of_nonempty_interior_point
    (region_convex n) (top_boundary p hd) ⟨_,hi⟩
  have hstrict : L (p.mass,d,-1) < L (p.mass,d,B) := by
    have he := (L.isOpenMap_of_ne_zero hL).image_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
    have he' : ∀ᶠ y in 𝓝[>] (L (p.mass,d,-1)), y ∈ L '' region n :=
      (nhdsWithin_le_nhds he)
    obtain ⟨y,⟨x,hx,hxy⟩,hy⟩ := (he'.and self_mem_nhdsWithin).exists
    exact lt_of_lt_of_le (show L (p.mass,d,-1) < y from hy) (hxy.ge.trans (hmax x hx))
  obtain ⟨y,hy,h0⟩ := costs_positive p hd hu.le
  have hB : 0 ≤ B := h0.trans (le_csSup (costs_bounded _ _) hy)
  rw [decode_field,decode_field] at hstrict
  have hk : 0 < height L := by
    by_contra! h
    linarith only [hstrict,h,mul_nonpos_of_nonneg_of_nonpos hB h]
  refine ⟨L,hk,?_,hmax⟩
  by_contra! hs
  let u := (height L*(B+1)+1) / (-slope L)
  have hu' : 0 < u := div_pos (by positivity) (neg_pos.mpr hs)
  have hm := hmax _ (region_basic p 0 (d := d-u) (b := -1)
    (by linarith only [hu,hu']) (by norm_num))
  simp only [add_zero,decode_field] at hm
  have he : u * -slope L = height L*(B+1)+1 := div_mul_cancel₀ _ (neg_pos.mpr hs).ne'
  change _ ≤ p.E (field L) + d*slope L + B*height L at hm
  linarith only [he,hm]

theorem supporting_value (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i) {d : ℝ}
    (hd : 0 ≤ d) (hu : d < p.H) : frontier p d ∈ dualValues p d := by
  obtain ⟨L,hk,hr,hmax⟩ := support_coefficients p hp hd hu
  let s := slope L / height L
  let z := fun i => (height L)⁻¹ * field L i
  have hs : 0 ≤ s := div_nonneg hr hk.le
  have expand (q : Law (Fin n)) (u v) :
      (q.E z + v + s*u) * height L = L (q.mass,u,v) := by
    rw [decode_field]
    unfold z s
    rw [E_mul]
    field_simp
    ring
  have hcap : ceiling z s ≤ p.E z + frontier p d + s*d := by
    refine (support_iff z hs _).mpr ?_
    intro C _ _ m hw
    obtain ⟨Y,_,hy,he⟩ := m.exact_score hw
    have hm : (m.marginal.mass,m.noise,m.Hstar) ∈ region n :=
      ⟨C,inferInstance,inferInstance,m,Y,0,hy,fun i => (add_zero _).symm,le_rfl,he.ge⟩
    apply (mul_le_mul_iff_left₀ hk).mp
    rw [expand,expand]
    exact hmax _ hm
  refine ⟨z,s,hs,le_antisymm ?_ (frontier_le p hd hu.le z s)⟩
  linarith only [hcap]

/-- At an exact conditional entropy d and exact positive marginal p,
the supremum equals the minimum of the continuous two-clock support bounds. -/
theorem fixed_frontier (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i) {d : ℝ}
    (hd : 0 ≤ d) (hu : d < p.H) :
    IsLUB (costs p d) (frontier p d) ∧ IsLeast (dualValues p d) (frontier p d) ∧
    sSup (costs p d) = sInf (dualValues p d) := by
  obtain ⟨y,hy,_⟩ := costs_positive p hd hu.le
  have hl : IsLeast (dualValues p d) (frontier p d) := by
    refine ⟨supporting_value p hp hd hu,?_⟩
    rintro _ ⟨z,s,_,rfl⟩
    exact frontier_le p hd hu.le z s
  exact ⟨isLUB_csSup ⟨y,hy⟩ (costs_bounded p d),hl,hl.csInf_eq.symm⟩

/-- Quantified finite approximation. Neither equality carries an epsilon. -/
theorem exact_approximation (p : Law (Fin n)) {d ε : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H)
    (he : 0 < ε) :
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n),
      m.positive ∧ m.marginal = p ∧ m.noise = d ∧
      frontier p d - ε < m.Hstar ∧ m.Hstar ≤ frontier p d := by
  obtain ⟨y,hy,_⟩ := costs_positive p hd hu
  obtain ⟨b,hb,hg⟩ := exists_lt_of_lt_csSup (s := costs p d) (show (costs p d).Nonempty from ⟨y,hy⟩)
    (show frontier p d - ε < sSup (costs p d) from sub_lt_self _ he)
  have hb' := le_csSup (costs_bounded _ _) hb
  obtain ⟨C,hC,dC,m,hw,hp,he',rfl⟩ := hb
  exact ⟨C,hC,dC,m,hw,hp,he',hg,hb'⟩

end DualClock
