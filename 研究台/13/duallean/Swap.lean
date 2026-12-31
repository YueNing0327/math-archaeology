/-
SPDX-License-Identifier: Apache-2.0
A finite transpose of an arbitrary channel. The original record plays the
role of seed for the transposed system. Its optimality is certified exactly.
-/
import FiniteClock

open Finset MeasureTheory RankRead RankRead.Law
noncomputable section
namespace DualClock
variable {C U : Type} [Fintype C] [Fintype U] {n : ℕ}

/-- A model with no extra list constraints. -/
def channel (w : Law C) (r : C → Law (Fin n)) : Model C n where
  w := w
  row := r
  allow _ _ := True
  good _ _ _ := trivial

def assignment (r : C → Law (Fin n)) : Partition n (C → Fin n) where
  code ω c := winner (r c) ω
  measurable f := by
    have he : {ω | (fun c => winner (r c) ω) = f} =
        ⋂ c, {ω | winner (r c) ω = f c} := by ext; simp [funext_iff]
    rw [he]
    exact MeasurableSet.iInter fun c => winner_cell _ _

end DualClock

namespace RankRead.Model
open DualClock
variable {C U : Type} [Fintype C] [Fintype U] {n : ℕ} (m : Model C n)

def transposeChannel (d : Law U) (F : U → C → Fin n) := channel d (output m.w F)

/-- A finite witness that a seed both reproduces every row and charges exactly
the original conditional entropy on the chosen coordinates. -/
def Saturated (d : Law U) (F : U → C → Fin n) (G : Scores U n) :=
  m.realizes d F ∧ Test d G ∧ ∀ c, d.E (fun u => G u (F u c)) = (m.row c).H

theorem saturation_identity {d : Law U} {F : U → C → Fin n} {G : Scores U n}
    (h : m.Saturated d F G) :
    d.E (fun u => (output m.w F u).E (G u)) = m.noise := by
  simp only [output,E_push]
  rw [E_comm d m.w (fun u c => G u (F u c))]
  exact m.w.E_congr h.2.2

section
variable [DecidableEq C]

theorem canonical_saturated :
    let P := assignment m.row
    m.Saturated P.law id P.score := by
  let P := assignment m.row
  have he (c : C) := P.winner_law (m.row c) (fun u => u c) (fun _ => rfl)
  exact ⟨fun c => (he c).1,P.test,fun c => (he c).2⟩

variable [DecidableEq U]

theorem transpose_values {d : Law U} {F : U → C → Fin n} {G : Scores U n}
    (h : m.Saturated d F G) :
    let z := m.transposeChannel d F
    z.marginal = m.marginal ∧ m.Hstar ≤ z.noise ∧ z.Hstar = m.noise := by
  let z := m.transposeChannel d F
  refine ⟨m.shift_marginal h.1,m.Hstar_le_seed d F h.1,le_antisymm ?_ ?_⟩
  · have hs : ∀ u, m.w.push (fun c => F u c) = z.row u := fun _ => rfl
    have hu := z.Hstar_le_seed m.w (fun c u => F u c) hs
    exact hu.trans (le_of_eq (m.w.E_congr fun c => congrArg Law.H (h.1 c)))
  · have he : z.earned G = m.noise := m.saturation_identity h
    exact he.ge.trans (z.score_lower h.2.1)

end

/-- Deleting zero-weight records preserves the score and its validity. -/
theorem active_valid {Y : Scores C n} (hy : Test m.w Y) :
    Test m.positivePart.w (fun c => Y c.val) := by
  intro q
  exact (m.active_E fun c => best q (Y c)).le.trans (hy q)

theorem active_noise : m.positivePart.noise = m.noise :=
  m.active_E (fun c => (m.row c).H)

theorem active_earned (Y : Scores C n) :
    m.positivePart.earned (fun c => Y c.val) = m.earned Y :=
  m.active_E (fun c => (m.row c).E (Y c))

variable [DecidableEq C]

theorem active_star_le : m.positivePart.Hstar ≤ m.Hstar := by
  obtain ⟨d,hd,he⟩ := m.Hstar_attained
  let F := fun (f : C → Fin n) (c : m.Active) => f c.val
  have hr : ∀ c, d.push (fun f => F f c) = m.positivePart.row c := fun c => hd c.val
  have heq (f : C → Fin n) : m.positivePart.w.push (F f) = m.w.push f := by
    refine by_E fun g => ?_
    rw [E_push,E_push]
    exact m.active_E (fun c => g (f c))
  have h := m.positivePart.Hstar_le_seed d F hr
  simp only [heq] at h
  exact h.trans he.le

def swapped := (m.transposeChannel (assignment m.row).law id).positivePart

/-- Finite, exact one-sided transposition, including positivity of all new record
weights. There is no approximation error in the new shared-seed optimum. -/
theorem swap_exact :
    m.swapped.positive ∧ m.swapped.marginal = m.marginal ∧
    m.Hstar ≤ m.swapped.noise ∧ m.swapped.Hstar = m.noise := by
  let P := assignment m.row
  let z := m.transposeChannel P.law id
  obtain ⟨hp,hd,hb⟩ := m.transpose_values m.canonical_saturated
  refine ⟨fun c => c.property,z.active_marginal.trans hp,hd.trans z.active_noise.ge,
    le_antisymm (z.active_star_le.trans hb.le) ?_⟩
  have he : z.earned P.score = m.noise := m.saturation_identity m.canonical_saturated
  rw [← he,← z.active_earned P.score]
  exact z.positivePart.score_lower (z.active_valid P.test)

end RankRead.Model

namespace DualClock
variable {n : ℕ}

/-- Equivalence of all affine upper bounds at the same fixed marginal. -/
theorem reciprocal_bounds (p : Law (Fin n)) (s B : ℝ) (hs : 0 ≤ s) :
    (∀ (C : Type) [Fintype C] [DecidableEq C] (m : Model C n),
      m.positive → m.marginal = p → m.Hstar + s*m.noise ≤ B) ↔
    (∀ (C : Type) [Fintype C] [DecidableEq C] (m : Model C n),
      m.positive → m.marginal = p → m.noise + s*m.Hstar ≤ B) := by
  constructor
  · intro h C _ _ m _ hp
    obtain ⟨hw,hp',hd,hb⟩ := m.swap_exact
    have he := h _ m.swapped hw (hp'.trans hp)
    rw [hb] at he
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd hs)).trans he
  · intro h C _ _ m _ hp
    obtain ⟨hw,hp',hd,hb⟩ := m.swap_exact
    have he := h _ m.swapped hw (hp'.trans hp)
    rw [hb] at he
    exact (add_le_add hd le_rfl).trans he

end DualClock
