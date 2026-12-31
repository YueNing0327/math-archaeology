/-
SPDX-License-Identifier: Apache-2.0
Finite records with arbitrary row laws and legal output lists.
The two optimization problems are stated as actual extrema over assignments
and laws on assignments, not as assumptions about a presumed optimal seed.
-/
import RankReading
import SortedLayer

open Finset Equiv
noncomputable section
namespace RankRead
open Law
variable {n : ℕ}

def rankLayer (k : Fin n) : Law (Fin n) :=
  (flat (Perm (Fin n))).push (fun p => p (chooseFirst 1 k p))

theorem rankLayer_mass (k j : Fin n) : (rankLayer k).mass j = B k j :=
  rank_mass (block_ne 1 k) (block_card 1 k) j

def profile (a : Law (Fin n)) := a.mix rankLayer

theorem profile_mass (a : Law (Fin n)) (j : Fin n) :
    (profile a).mass j = ∑ k, a.mass k * B k j := by
  simp only [profile, mix, E, rankLayer_mass]

/-- w may contain zero-mass records. Every positive cell of a row must be legal. -/
structure Model (C : Type) [Fintype C] (n : ℕ) where
  w : Law C
  row : C → Law (Fin n)
  allow : C → Fin n → Prop
  good : ∀ c x, 0 < (row c).mass x → allow c x

namespace Model
variable {C : Type} [Fintype C] (m : Model C n)

def marginal := m.w.mix m.row

def Q (j : ℕ) := m.w.E (fun c => (m.row c).top j)

def alpha := m.w.mix (fun c => (m.row c).layer)

def b := profile m.alpha

theorem Q_best (j : ℕ) : IsGreatest
    {v : ℝ | ∃ s : C → Finset (Fin n), (∀ c, (s c).card ≤ j) ∧
      m.w.E (fun c => ∑ x ∈ s c, (m.row c).mass x) = v} (m.Q j) := by
  constructor
  · choose s hs he using fun c => (m.row c).top_attained j
    exact ⟨s, hs, m.w.E_congr he⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact m.w.E_mono fun c _ => (m.row c).top_optimal (s c) (hs c)

theorem Q_mixture (j : ℕ) : m.Q j =
    m.alpha.E (fun k => min ((j : ℝ) / (k.val + 1 : ℝ)) 1) := by
  rw [alpha, E_mix]
  exact m.w.E_congr fun c => (m.row c).top_rep j

theorem Q_end (j : ℕ) (hj : n ≤ j) : m.Q j = 1 := by
  have h : ∀ c, (m.row c).top j = 1 := by
    intro c
    rw [top_clip, min_eq_right hj, ranked_total]
  simp only [Q, h, E_const]

theorem Q_zero : m.Q 0 = 0 := by simp only [Q, top, range_zero, sum_empty, E_const]

theorem alpha_bend (k : Fin n) : m.alpha.mass k = (k.val + 1 : ℝ) *
    (2 * m.Q (k.val + 1) - m.Q k.val - m.Q (k.val + 2)) := by
  change m.w.E (fun c => (m.row c).layer.mass k) = _
  simp only [layer_bend, E_mul, E_sub, Q]

theorem b_formula (j : Fin n) : m.b.mass j =
    ∑ k : Fin n, ((k.val + 1 : ℝ) * (2 * m.Q (k.val + 1) - m.Q k.val - m.Q (k.val + 2))) *
      (((n - 1 - j.val).choose k.val : ℝ) / (n.choose (k.val + 1) : ℝ)) := by
  simp only [b, profile_mass, alpha_bend, B]

def legal (f : C → Fin n) := ∀ c, m.allow c (f c)

def cost (f : C → Fin n) := (m.w.push f).H

def fixedValues := {v : ℝ | ∃ f, m.legal f ∧ m.cost f = v}

def M := sInf m.fixedValues

theorem fixed_attained : ∃ f, m.legal f ∧ m.cost f = m.M := by
  classical
  have hp : ∀ c, ∃ x, 0 < (m.row c).mass x := by
    intro c
    by_contra hx
    have h : ∀ x, (m.row c).mass x ≤ 0 := fun x => le_of_not_gt (fun h => hx ⟨x,h⟩)
    have hsum : ∑ x, (m.row c).mass x ≤ 0 := sum_nonpos (fun x _ => h x)
    rw [total] at hsum
    exact one_pos.not_ge hsum
  choose f hf using hp
  let s := univ.filter m.legal
  have hne : s.Nonempty := ⟨f, mem_filter.mpr ⟨mem_univ _, fun c => m.good c _ (hf c)⟩⟩
  obtain ⟨g, hg, hmin⟩ := s.exists_min_image m.cost hne
  have hlegal : m.legal g := (mem_filter.mp hg).2
  refine ⟨g,hlegal,Eq.symm (IsLeast.csInf_eq (s := m.fixedValues) ?_)⟩
  refine ⟨⟨g,hlegal,rfl⟩, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  exact hmin d (mem_filter.mpr ⟨mem_univ _,hd⟩)

theorem M_le {f : C → Fin n} (hf : m.legal f) : m.M ≤ m.cost f := by
  have hbd : BddBelow m.fixedValues := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, _, rfl⟩
    exact (m.w.push g).H_nonneg
  exact csInf_le hbd ⟨f,hf,rfl⟩

variable [DecidableEq C]

/-- A finite shared seed can always be merged by the assignment it chooses.
Conversely any such law can itself serve as a seed independent of the records. -/
def represents (d : Law (C → Fin n)) := ∀ c, d.push (fun f => f c) = m.row c

def seedValues := {v : ℝ | ∃ d, m.represents d ∧ d.E m.cost = v}

def Hstar := sInf m.seedValues

theorem seedValues_ne : m.seedValues.Nonempty := by
  refine ⟨_, table m.row, ?_, rfl⟩
  intro c
  refine by_E fun f => ?_
  rw [E_push, E_table]

theorem represented_legal {d : Law (C → Fin n)} (hd : m.represents d)
    {f : C → Fin n} (hf : 0 < d.mass f) : m.legal f := by
  intro c
  have h := push_pos (fun g : C → Fin n => g c) hf
  rw [hd c] at h
  exact m.good c _ h

theorem M_le_Hstar : m.M ≤ m.Hstar := by
  refine le_csInf m.seedValues_ne ?_
  rintro _ ⟨d, hd, rfl⟩
  exact (d.E_const m.M).symm.le.trans
    (d.E_mono fun f hf => m.M_le (m.represented_legal hd hf))

theorem Hstar_le {d : Law (C → Fin n)} (hd : m.represents d) : m.Hstar ≤ d.E m.cost := by
  have hbd : BddBelow m.seedValues := by
    refine ⟨0, ?_⟩
    rintro _ ⟨e, _, rfl⟩
    rw [← e.E_const 0]
    exact e.E_mono fun f _ => (m.w.push f).H_nonneg
  exact csInf_le hbd ⟨d,hd,rfl⟩

/-- Encode any finite seed, retaining its exact row laws and expected entropy. -/
theorem Hstar_le_seed {U : Type} [Fintype U] (d : Law U) (F : U → C → Fin n)
    (h : ∀ c, d.push (fun u => F u c) = m.row c) :
    m.Hstar ≤ d.E (fun u => (m.w.push (F u)).H) := by
  have hd : m.represents (d.push F) := by
    intro c
    rw [push_comp]
    exact h c
  simpa only [E_push, cost] using m.Hstar_le hd

end Model
end RankRead
