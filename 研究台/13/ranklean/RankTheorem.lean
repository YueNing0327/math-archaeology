/-
SPDX-License-Identifier: Apache-2.0
The common priority seed and the exact finite-n lower bound.
-/
import Experiment

open Finset Equiv
noncomputable section
namespace RankRead
open Law

variable {n : ℕ}

theorem rank_independent_of_order (e : Perm (Fin n)) (k : Fin n) :
    (flat (Perm (Fin n))).push (fun p => p (chooseFirst e k p)) = rankLayer k := by
  ext j
  rw [rankLayer_mass]
  exact rank_mass (block_ne e k) (block_card e k) j

abbrev Seed (C : Type) (n : ℕ) := (C → Fin n) × Perm (Fin n)

namespace Model
variable {C : Type} [Fintype C] [DecidableEq C] (m : Model C n)

/-- The product law is sampled before the record. -/
def seed : Law (Seed C n) :=
  (table (fun c => (m.row c).layer)).pair (flat (Perm (Fin n)))

def assign (u : Seed C n) (c : C) : Fin n :=
  chooseFirst (m.row c).order (u.1 c) u.2

def givenSeed (u : Seed C n) := m.w.push (m.assign u)

theorem seed_row (c : C) :
    m.seed.push (fun u => m.assign u c) = m.row c := by
  refine by_E fun f => ?_
  rw [E_push, seed, E_pair]
  calc
    _ = (m.row c).layer.E (fun k => (uniformList (m.row c).order k).E f) := by
      simp only [uniformList, E_push]
      exact E_table (fun a => (m.row a).layer) c
        (fun k => (flat (Perm (Fin n))).E (fun p => f (chooseFirst (m.row c).order k p)))
    _ = _ := by rw [← E_mix, reproduce]

theorem seed_fair [NeZero n] (x : Fin n) :
    m.seed.push (fun u => u.2 x) = flat (Fin n) := by
  refine by_E fun f => ?_
  rw [E_push, seed, E_pair]
  dsimp only
  rw [E_const, ← E_push _ (fun p : Perm (Fin n) => p x) f, fair_label]

theorem seed_marginal : m.seed.mix m.givenSeed = m.marginal := by
  refine by_E fun f => ?_
  simp only [E_mix, givenSeed, E_push, marginal]
  rw [E_comm m.seed m.w (fun u c => f (m.assign u c))]
  exact m.w.E_congr fun c => (E_push m.seed (fun u => m.assign u c) f).symm.trans
    (congrArg (fun p => p.E f) (m.seed_row c))

theorem seed_rank_row (c : C) (f : Fin n → ℝ) :
    m.seed.E (fun u => f (u.2 (m.assign u c))) =
      (m.row c).layer.E (fun k => (rankLayer k).E f) := by
  rw [seed, E_pair]
  have h (k : Fin n) : (rankLayer k).E f =
      (flat (Perm (Fin n))).E (fun p => f (p (chooseFirst (m.row c).order k p))) := by
    rw [← rank_independent_of_order (m.row c).order k, E_push]
  simp only [h]
  exact E_table (fun a => (m.row a).layer) c
    (fun k => (flat (Perm (Fin n))).E (fun p => f (p (chooseFirst (m.row c).order k p))))

theorem seed_ranks : ranks m.seed m.givenSeed Prod.snd = m.b := by
  refine by_E fun f => ?_
  simp only [ranks, E_mix, givenSeed, E_push, b, profile, alpha]
  rw [E_comm m.seed m.w (fun u c => f (u.2 (m.assign u c)))]
  exact m.w.E_congr fun c => m.seed_rank_row c f

/-- Equation (1), in the form log n − H(b) ≤ H(X) − H* ≤ H(X) − M. -/
theorem rank_bound [NeZero n] :
    Real.log n - m.b.H ≤ m.marginal.H - m.Hstar ∧
    m.marginal.H - m.Hstar ≤ m.marginal.H - m.M := by
  have h := rank_reading m.seed m.givenSeed Prod.snd m.seed_fair
  rw [Fintype.card_fin, seed_ranks, seed_marginal] at h
  exact ⟨h.trans (sub_le_sub_left (m.Hstar_le_seed m.seed m.assign m.seed_row) _),
    sub_le_sub_left m.M_le_Hstar _⟩

end Model

/-- Relative entropy against the strictly positive uniform reference. -/
def divergence (p q : Law (Fin n)) : ℝ :=
  p.E (fun j => Real.log (p.mass j / q.mass j))

theorem divergence_flat [NeZero n] (p : Law (Fin n)) :
    divergence p (flat (Fin n)) = Real.log n - p.H := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  calc
    _ = p.E (fun j => Real.log (p.mass j) + Real.log n) := by
      unfold divergence E
      refine sum_congr rfl fun j _ => ?_
      rcases (p.nonneg j).eq_or_lt with hz|hp
      · rw [← hz, zero_mul, zero_mul]
      · simp only [flat, Fintype.card_fin, one_div, div_inv_eq_mul, Real.log_mul hp.ne' hn.ne']
    _ = _ := by rw [E_add, E_const, H]; ring

theorem divergence_nonneg [NeZero n] (p : Law (Fin n)) :
    0 ≤ divergence p (flat (Fin n)) := by
  let u := flat (Fin n)
  have hu (x) : 0 < u.mass x := by
    change 0 < 1 / (Fintype.card (Fin n) : ℝ)
    positivity
  have h := p.log_score u.mass u.nonneg (fun x _ => hu x)
  have hlog : p.E (fun x => Real.log (u.mass x)) = -Real.log n := by
    simp only [u, flat, E_const, Fintype.card_fin, one_div, Real.log_inv]
  rw [hlog, u.total] at h
  rw [divergence_flat, H]
  linarith only [h]

end RankRead
