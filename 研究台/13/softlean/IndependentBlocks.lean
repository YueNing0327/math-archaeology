/-
SPDX-License-Identifier: Apache-2.0
Product systems, possibly different one-letter channels and product readings.
-/
import Signal

open Finset RankRead RankRead.Law
open scoped Classical
noncomputable section
namespace SoftPrice

variable {C X : Type} [Fintype C] [Fintype X] {N : ℕ}

def productRead (z : Fin N → X → ℝ) (x : Fin N → X) := ∏ i, z i (x i)

theorem E_product (p : Fin N → Law X) (z : Fin N → X → ℝ) :
    (table p).E (productRead z) = ∏ i, (p i).E (z i) := by
  simp only [E,table,productRead,Fintype.prod_sum,prod_mul_distrib]

theorem atom_product {p : Fin N → Law X} {x : Fin N → X}
    (h : 0 < (table p).mass x) (i : Fin N) : 0 < (p i).mass (x i) := by
  rcases ((p i).nonneg (x i)).eq_or_lt with hz|hp
  · exact False.elim (h.ne' (prod_eq_zero (mem_univ i) hz.symm))
  · exact hp

theorem H_product (p : Fin N → Law X) : (table p).H = ∑ i, (p i).H := by
  have he : (table p).E (fun x => Real.log ((table p).mass x)) =
      (table p).E (fun x => ∑ i, Real.log ((p i).mass (x i))) := by
    apply E_support
    intro x hx
    exact Real.log_prod (s := univ) (fun i _ => (atom_product hx i).ne')
  rw [H,he,E_sum (table p) univ (fun i x => Real.log ((p i).mass (x i))),← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [E_table p i (fun x => Real.log ((p i).mass x))]
  rfl

theorem centered_product (hn : 0 < N) (p : Fin N → Law X) (z : Fin N → X → ℝ)
    (hz : ∀ i, (p i).E (z i) = 0) : (table p).E (productRead z) = 0 := by
  rw [E_product]
  exact prod_eq_zero (mem_univ (⟨0,hn⟩ : Fin N)) (hz _)

theorem variance_product (hn : 0 < N) (p : Fin N → Law X) (z : Fin N → X → ℝ)
    (hz : ∀ i, (p i).E (z i) = 0) :
    variance (table p) (productRead z) = ∏ i, variance (p i) (z i) := by
  have hsq : (fun x => (productRead z x)^2) = productRead (fun i x => z i x ^ 2) := by
    funext x
    exact (prod_pow _ _ _).symm
  rw [variance,centered_product hn p z hz,hsq,E_product]
  simp only [variance,hz,sq,zero_mul,sub_zero]

def independent (r : Fin N → Rows C X) (c : Fin N → C) := table (fun i => r i (c i))

namespace System
variable (s : System C X)

def block (N : ℕ) : System (Fin N → C) (Fin N → X) where
  w := table (fun _ => s.w)
  positive x := prod_pos (s := univ) (fun i _ => s.positive (x i))
  menu c := univ.filter (fun x => ∀ i, x i ∈ s.menu (c i))
  available c := by
    choose f hf using fun i => s.available (c i)
    exact ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩

theorem independent_allowed {r : Fin N → Rows C X} (hr : ∀ i, s.allowed (r i)) :
    (s.block N).allowed (independent r) := by
  intro c x hx
  exact mem_filter.mpr ⟨mem_univ _,fun i =>
    hr i _ _ (atom_product (p := fun i => r i (c i)) hx i)⟩

theorem independent_marginal (r : Fin N → Rows C X) :
    (s.block N).marginal (independent r) = table (fun i => s.marginal (r i)) := by
  ext x
  exact E_product (fun _ : Fin N => s.w) (fun i c => (r i c).mass (x i))

theorem independent_cost (θ : ℝ) (r : Fin N → Rows C X) :
    (s.block N).cost θ (independent r) = ∑ i, s.cost θ (r i) := by
  have he : (s.block N).inputNoise (independent r) = ∑ i, s.inputNoise (r i) := by
    change (table (fun _ : Fin N => s.w)).E (fun c => (table (fun i => r i (c i))).H) = _
    simp only [H_product]
    rw [E_sum (table (fun _ : Fin N => s.w)) univ (fun i c => (r i (c i)).H)]
    exact sum_congr rfl fun i _ => E_table (fun _ : Fin N => s.w) i (fun c => (r i c).H)
  rw [cost,independent_marginal,H_product,he,mul_sum,← sum_sub_distrib]
  rfl

theorem witness_product (hn : 0 < N) {r : Fin N → Rows C X} {z : Fin N → X → ℝ}
    {ρ : Fin N → ℝ} (hz : ∀ i, s.Witness (r i) (ρ i) (z i)) :
    (s.block N).Witness (independent r) (∏ i, ρ i) (productRead z) := by
  have h₁ : ∀ i, (s.marginal (r i)).E (z i) = 0 := fun i => (hz i).1
  have h₂ : ∀ i, s.w.E (condMean (r i) (z i)) = 0 := by
    intro i
    unfold condMean
    rw [← E_mix s.w (r i) (z i)]
    exact h₁ i
  have hc : condMean (independent r) (productRead z) =
      productRead (fun i => condMean (r i) (z i)) := by
    funext c
    exact E_product (fun i => r i (c i)) z
  unfold Witness between
  rw [independent_marginal,hc,variance_product hn _ _ h₁]
  refine ⟨centered_product hn _ _ h₁,prod_pos (fun i _ => (hz i).2.1),?_⟩
  change variance (table (fun _ : Fin N => s.w)) _ ≤ _
  rw [variance_product hn (fun _ => s.w) _ h₂,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => variance_nonneg _ _) (fun i _ => (hz i).2.2)

variable [DecidableEq X]

/-- A product of variance ratios below θ directly certifies a better joint design.
None of the one-letter channels is required to be optimal. -/
theorem product_failure (hn : 0 < N) {θ : ℝ} (hθ : θ < 1)
    {r : Fin N → Rows C X} (hr : ∀ i, s.allowed (r i)) {z : Fin N → X → ℝ}
    {ρ : Fin N → ℝ} (hz : ∀ i, s.Witness (r i) (ρ i) (z i)) (hρ : ∏ i, ρ i < θ) :
    (s.block N).price θ < (s.block N).cost θ (independent r) := by
  have ha := s.independent_allowed hr
  refine lt_of_le_of_ne ((s.block N).price_le θ ha) ?_
  intro he
  have hs := (s.block N).spectral hθ (r := independent r) ⟨ha,he.symm⟩ (productRead z)
  have hw := s.witness_product hn hz
  exact (mul_lt_mul_of_pos_right hρ hw.2.1).not_ge (hs.trans hw.2.2)

end System
end SoftPrice
