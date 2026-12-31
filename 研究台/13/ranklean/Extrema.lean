/-
SPDX-License-Identifier: Apache-2.0
The seed optimum is attained, and the sharp example may be taken to have
only strictly positive record weights.
-/
import SharpRank

open Finset
noncomputable section
namespace RankRead
open Law

variable {n : ℕ} {C : Type} [Fintype C]

namespace Model
variable (m : Model C n)

section Attainment
variable [DecidableEq C]

/-- A compact polytope: all laws of deterministic assignments with the given rows. -/
def feasible : Set ((C → Fin n) → ℝ) :=
  (Set.univ.pi (fun _ => Set.Icc 0 1) ∩ {t | ∑ f, t f = 1}) ∩
    ⋂ c : C, ⋂ x : Fin n, {t | ∑ f, t f * (if f c = x then 1 else 0) = (m.row c).mass x}

theorem feasible_compact : IsCompact m.feasible := by
  apply IsCompact.inter_right
  · exact (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
      (isClosed_eq (continuous_finsetSum _ fun f _ => continuous_apply f) continuous_const)
  · exact isClosed_iInter fun c => isClosed_iInter fun x => isClosed_eq
      (continuous_finsetSum _ fun f _ => (continuous_apply f).mul continuous_const)
      continuous_const

theorem feasible_of_rep {d : Law (C → Fin n)} (hd : m.represents d) :
    d.mass ∈ m.feasible := by
  refine ⟨⟨?_,d.total⟩,Set.mem_iInter.mpr fun c => Set.mem_iInter.mpr fun x => ?_⟩
  · intro f _
    exact ⟨d.nonneg f, (single_le_sum (fun g _ => d.nonneg g) (mem_univ f)).trans d.total.le⟩
  · exact congrArg (fun p : Law (Fin n) => p.mass x) (hd c)

theorem Hstar_attained :
    ∃ d : Law (C → Fin n), m.represents d ∧ d.E m.cost = m.Hstar := by
  obtain ⟨_, d₀, hd₀, _⟩ := m.seedValues_ne
  let F := fun t : (C → Fin n) → ℝ => ∑ f, t f * m.cost f
  have hc : Continuous F :=
    continuous_finsetSum _ fun f _ => (continuous_apply f).mul continuous_const
  obtain ⟨t,ht,hmin⟩ := m.feasible_compact.exists_isMinOn
    ⟨_,m.feasible_of_rep hd₀⟩ hc.continuousOn
  let d : Law (C → Fin n) := ⟨t, fun f => (ht.1.1 f (Set.mem_univ _)).1, ht.1.2⟩
  have hd : m.represents d := by
    intro c
    ext x
    exact Set.mem_iInter.mp (Set.mem_iInter.mp ht.2 c) x
  refine ⟨d,hd,le_antisymm ?_ (m.Hstar_le hd)⟩
  apply le_csInf m.seedValues_ne
  rintro _ ⟨d',hd',rfl⟩
  exact hmin (m.feasible_of_rep hd')

/-- Full inequality, including nonnegativity and the KL identity. -/
theorem equation_one [NeZero n] :
    0 ≤ divergence m.b (flat (Fin n)) ∧
    divergence m.b (flat (Fin n)) = Real.log n - m.b.H ∧
    Real.log n - m.b.H ≤ m.marginal.H - m.Hstar ∧
    m.marginal.H - m.Hstar ≤ m.marginal.H - m.M :=
  ⟨divergence_nonneg m.b, divergence_flat m.b, m.rank_bound⟩

end Attainment

abbrev Active := {c : C // 0 < m.w.mass c}

theorem active_sum (g : C → ℝ) :
    ∑ c : m.Active, m.w.mass c.val * g c.val = ∑ c, m.w.mass c * g c := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun c => 0 < m.w.mass c)
    (fun c => m.w.mass c * g c)]
  refine (add_zero _).symm.trans ?_
  congr 1
  symm
  refine sum_eq_zero fun c _ => ?_
  rw [le_antisymm (le_of_not_gt c.property) (m.w.nonneg _), zero_mul]

def positivePart : Model m.Active n where
  w :=
    { mass := fun c => m.w.mass c.val
      nonneg := fun c => c.property.le
      total := by simpa only [mul_one, total] using m.active_sum (fun _ => 1) }
  row c := m.row c.val
  allow c := m.allow c.val
  good c := m.good c.val

theorem active_E (g : C → ℝ) : m.positivePart.w.E (fun c => g c.val) = m.w.E g :=
  m.active_sum g

theorem active_marginal : m.positivePart.marginal = m.marginal := by
  ext x
  exact m.active_E (fun c => (m.row c).mass x)

theorem active_Q : m.positivePart.Q = m.Q :=
  funext fun j => m.active_E (fun c => (m.row c).top j)

theorem active_M [DecidableEq C] : m.M ≤ m.positivePart.M := by
  obtain ⟨g,hg,he⟩ := m.positivePart.fixed_attained
  obtain ⟨f,hf,_⟩ := m.fixed_attained
  let G := fun c => if h : 0 < m.w.mass c then g ⟨c,h⟩ else f c
  have hG : m.legal G := by
    intro c
    by_cases h : 0 < m.w.mass c
    · rw [show G c = g ⟨c,h⟩ from dite_eq_left h]
      exact hg ⟨c,h⟩
    · rw [show G c = f c from dite_eq_right h]
      exact hf _
  have heq : m.w.push G = m.positivePart.w.push g := by
    refine by_E fun φ => ?_
    rw [E_push, E_push, ← m.active_E (fun c => φ (G c))]
    exact E_congr _ fun c => by simp only [G, dite_eq_left c.property]
  rw [← he, cost, ← heq]
  exact m.M_le hG

/-- The positive record witness constructed directly from the input curve. -/
def sharpModel := (symmetric m.alpha).positivePart

theorem positive_sharp [NeZero n] :
    (∀ c, 0 < m.sharpModel.w.mass c) ∧ m.sharpModel.Q = m.Q ∧
    m.sharpModel.marginal = flat (Fin n) ∧ m.sharpModel.b = m.b ∧
    m.sharpModel.M = m.b.H ∧ m.sharpModel.Hstar = m.b.H ∧
    m.sharpModel.marginal.H - m.sharpModel.M = Real.log n - m.b.H ∧
    m.sharpModel.marginal.H - m.sharpModel.Hstar = Real.log n - m.b.H := by
  let z := m.sharpModel
  have hQ : z.Q = m.Q := (symmetric m.alpha).active_Q.trans
    (funext fun j => (symmetric_Q m.alpha j).trans (m.Q_mixture j).symm)
  have hb : z.b = m.b := by
    ext j
    rw [z.b_formula, m.b_formula, hQ]
  have hp : z.marginal = flat (Fin n) :=
    (symmetric m.alpha).active_marginal.trans (symmetric_marginal _)
  have hh : z.marginal.H = Real.log n := by rw [hp,H_flat,Fintype.card_fin]
  have h₁ : m.b.H ≤ z.M :=
    (symmetric_values m.alpha).1.ge.trans (symmetric m.alpha).active_M
  have h₂ := z.rank_bound.1
  rw [hb, hh] at h₂
  have h₃ := z.M_le_Hstar
  have hm : z.M = m.b.H := by linarith only [h₁,h₂,h₃]
  have hs : z.Hstar = m.b.H := by linarith only [h₁,h₂,h₃]
  refine ⟨fun c => c.property, hQ, hp, hb, hm, hs, ?_, ?_⟩
  · exact congrArg₂ (· - ·) hh hm
  · exact congrArg₂ (· - ·) hh hs

end Model
end RankRead
