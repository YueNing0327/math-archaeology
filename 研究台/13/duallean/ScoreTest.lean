/-
SPDX-License-Identifier: Apache-2.0
A computable lower certificate applying to every representation of a finite channel.
-/
import SeedCompression
import PowerRows

open Finset RankRead RankRead.Law SoftPrice
noncomputable section
namespace DualClock

variable {n : ℕ} {C U : Type} [Fintype C] [Fintype U]

abbrev Scores (C : Type) (n : ℕ) := C → Fin n → ℝ

def active (q : Law (Fin n)) := univ.filter fun i => 0 < q.mass i

theorem active_ne (q : Law (Fin n)) : (active q).Nonempty := by
  obtain ⟨x,hx⟩ := q.positive_atom
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩

/-- The logarithm is evaluated only on the positive support. -/
def best (q : Law (Fin n)) (y : Fin n → ℝ) :=
  (active q).sup' (active_ne q) (fun x => Real.log (q.mass x) + y x)

def Test (w : Law C) (Y : Scores C n) :=
  ∀ q : Law (Fin n), w.E (fun c => best q (Y c)) ≤ 0

def Valid (w : Law C) (Y : Scores C n) :=
  ∀ f : C → Fin n, w.E (fun c => Y c (f c)) ≤ (w.push f).H

theorem best_ge (q : Law (Fin n)) (y : Fin n → ℝ) (x : Fin n) (hx : 0 < q.mass x) :
    Real.log (q.mass x) + y x ≤ best q y :=
  le_sup' (fun i => Real.log (q.mass i) + y i) (mem_filter.mpr ⟨mem_univ _,hx⟩)

theorem test_iff (w : Law C) (Y : Scores C n) : Test w Y ↔ Valid w Y := by
  constructor
  · intro h f
    let q := w.push f
    have hg := w.E_mono (f := fun c => Real.log (q.mass (f c)) + Y c (f c))
      (g := fun c => best q (Y c)) (fun c hc => best_ge q (Y c) _ (push_pos f hc))
    have he := hg.trans (h q)
    rw [E_add, ← E_push w f (fun x => Real.log (q.mass x))] at he
    change _ ≤ -q.E (fun x => Real.log (q.mass x))
    change q.E (fun x => Real.log (q.mass x)) + _ ≤ 0 at he
    linarith only [he]
  · intro h q
    have hex (c) : ∃ x ∈ active q, best q (Y c) = Real.log (q.mass x) + Y c x :=
      exists_mem_eq_sup' (active_ne q) _
    choose f hf he using hex
    have hs : Dominates q (w.push f) := by
      intro x hx
      obtain ⟨c,_,rfl⟩ := push_active hx
      exact (mem_filter.mp (hf c)).2
    have hbound := (h f).trans (cross_lower hs)
    rw [cross,E_push] at hbound
    simp only [he,E_add]
    linarith only [hbound]

/-- A finite score table compressed to another finite record by conditional expectation. -/
theorem valid_projection (w : Law C) (Y : Scores C n) (hY : Valid w Y)
    (v : Law U) (L : Scores U n) (g : C → U)
    (hv : ∀ f : U → Fin n, v.E (fun u => L u (f u)) = w.E (fun c => Y c (f (g c))))
    [DecidableEq U] (hw : w.push g = v) : Valid v L := by
  intro f
  rw [hv,← hw,push_comp]
  exact hY _

end DualClock

namespace RankRead.Model
open DualClock
variable {n : ℕ} {C U : Type} [Fintype C] [Fintype U] (m : Model C n)

def noise := m.w.E (fun c => (m.row c).H)
def earned (Y : Scores C n) := m.w.E (fun c => (m.row c).E (Y c))

def realizes (d : Law U) (F : U → C → Fin n) :=
  ∀ c, d.push (fun u => F u c) = m.row c

theorem shift_earned {d : Law U} {F : U → C → Fin n} (hr : m.realizes d F) (Y : Scores C n) :
    m.earned Y = d.E (fun u => m.w.E (fun c => Y c (F u c))) := by
  rw [E_comm d m.w (fun u c => Y c (F u c))]
  refine m.w.E_congr fun c => ?_
  rw [← E_push d (fun u => F u c) (Y c),hr c]

theorem shift_marginal {d : Law U} {F : U → C → Fin n} (hr : m.realizes d F) :
    d.mix (fun u => m.w.push (F u)) = m.marginal := by
  refine by_E fun z => ?_
  rw [E_mix,marginal,E_mix]
  simp only [E_push]
  rw [E_comm d m.w (fun u c => z (F u c))]
  exact m.w.E_congr fun c => by rw [← E_push d (fun u => F u c) z,hr c]

variable [DecidableEq C]

theorem earned_le {Y : Scores C n} (hY : Valid m.w Y) : m.earned Y ≤ m.Hstar := by
  obtain ⟨d,hd,hcost⟩ := m.Hstar_attained
  rw [← hcost, m.shift_earned (F := id) (d := d) hd]
  exact d.E_mono fun f _ => hY f

/-- Equation (10) tested on each deterministic assignment, and hence on every seed. -/
theorem score_lower {Y : Scores C n} (hY : Test m.w Y) : m.earned Y ≤ m.Hstar :=
  m.earned_le ((test_iff _ _).mp hY)

theorem bracketing {d : Law U} {F : U → C → Fin n} (hr : m.realizes d F)
    {Y : Scores C n} (hY : Test m.w Y) :
    m.earned Y ≤ m.Hstar ∧ m.Hstar ≤ d.E (fun u => (m.w.push (F u)).H) :=
  ⟨m.score_lower hY,m.Hstar_le_seed d F hr⟩

end RankRead.Model
