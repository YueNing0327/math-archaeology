/-
SPDX-License-Identifier: Apache-2.0
A single symmetric model attains both bounds. The entropy comparison uses a
sorted logarithmic score, so no strictly positive assumption or majorization
theorem is needed.
-/
import RankTheorem

open Finset Equiv
noncomputable section
namespace RankRead
open Law

section Improvement
variable {A X : Type} [Fintype A] [Fintype X] [DecidableEq X]

theorem push_active {w : Law A} {g : A → X} {x : X} (hx : 0 < (w.push g).mass x) :
    ∃ a, 0 < w.mass a ∧ g a = x := by
  by_contra h
  refine hx.not_ge ?_
  change (∑ a, w.mass a * (if g a = x then 1 else 0)) ≤ 0
  refine sum_nonpos fun a _ => ?_
  split
  next he =>
    rw [mul_one]
    exact le_of_not_gt fun ha => h ⟨a, ha, he⟩
  next => rw [mul_zero]

/-- Reassigning each record to a label at least as frequent in the old assignment
cannot increase output entropy. This also handles labels of old mass zero. -/
theorem improve (w : Law A) (f g : A → X)
    (hh : ∀ a, (w.push f).mass (f a) ≤ (w.push f).mass (g a)) :
    (w.push g).H ≤ (w.push f).H := by
  let p := w.push f
  let q := w.push g
  have hs : ∀ x, 0 < q.mass x → 0 < p.mass x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := push_active (w := w) (g := g) hx
    exact lt_of_lt_of_le (push_pos f ha) (hh a)
  have h := q.log_score p.mass p.nonneg hs
  rw [p.total, sub_self] at h
  have h' : p.E (fun x => Real.log (p.mass x)) ≤ q.E (fun x => Real.log (p.mass x)) := by
    rw [show p = w.push f from rfl, show q = w.push g from rfl, E_push, E_push]
    exact w.E_mono fun a ha => Real.log_le_log (push_pos f ha) (hh a)
  exact neg_le_neg (h'.trans (sub_nonpos.mp h))

end Improvement

variable {n : ℕ}

theorem uniformList_rotate (e : Perm (Fin n)) (k : Fin n) :
    uniformList e k = (uniformList 1 k).push e := by
  ext x
  obtain ⟨i,rfl⟩ := e.surjective x
  rw [uniformList_at, push_perm]
  exact (uniformList_at 1 k i).symm

theorem first_rotate (e p : Perm (Fin n)) (k : Fin n) :
    p (chooseFirst e k p) = (p * e) (chooseFirst 1 k (p * e)) := by
  have h : block 1 k = Iic k := by
    ext x
    simp only [block, mem_map_equiv, Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
  have hf := (first_rank_iff (block_ne 1 k) (p * e) ((p * e) (chooseFirst 1 k (p * e)))).mp rfl
  apply (first_rank_iff (block_ne e k) p _).mpr
  rw [h, map_mul] at hf
  exact hf

abbrev SymRec (n : ℕ) := Fin n × Perm (Fin n)

/-- Choose k according to a, then mark the first k+1 elements of a uniform permutation.
This realizes the uniform subset by splitting equal-list records, with no enumeration. -/
def symmetric (a : Law (Fin n)) : Model (SymRec n) n where
  w := a.pair (flat (Perm (Fin n)))
  row c := uniformList c.2 c.1
  allow c x := x ∈ block c.2 c.1
  good c x hx := by
    by_contra h
    rw [uniformList_mass, ite_eq_right h] at hx
    exact lt_irrefl _ hx

def priority (p : Perm (Fin n)) (c : SymRec n) : Fin n := chooseFirst c.2 c.1 p

theorem priority_legal (a : Law (Fin n)) (p : Perm (Fin n)) :
    (symmetric a).legal (priority p) :=
  fun c => first_mem (block_ne c.2 c.1) p

theorem symmetric_Q (a : Law (Fin n)) (j : ℕ) :
    (symmetric a).Q j = a.E (fun k => min ((j : ℝ) / (k.val + 1 : ℝ)) 1) := by
  simp only [Model.Q, symmetric, E_pair, top_uniform, E_const]

theorem symmetric_marginal [NeZero n] (a : Law (Fin n)) :
    (symmetric a).marginal = flat (Fin n) := by
  refine by_E fun f => ?_
  simp only [Model.marginal, symmetric, E_mix, E_pair]
  refine (a.E_congr (g := fun _ => (flat (Fin n)).E f) ?_).trans (a.E_const _)
  intro k
  have h (e : Perm (Fin n)) : (uniformList e k).E f =
      (uniformList 1 k).E (fun i => f (e i)) := by rw [uniformList_rotate e k, E_push]
  simp only [h]
  rw [E_comm (flat (Perm (Fin n))) (uniformList 1 k) (fun e i => f (e i))]
  refine (E_congr _ (g := fun _ => (flat (Fin n)).E f) ?_).trans (E_const _ _)
  intro i
  rw [← E_push _ (fun e : Perm (Fin n) => e i) f, fair_label]

theorem priority_profile (a : Law (Fin n)) (p : Perm (Fin n)) :
    (((symmetric a).w.push (priority p)).push p) = profile a := by
  refine by_E fun f => ?_
  simp only [E_push, symmetric, E_pair, priority, profile, E_mix]
  refine a.E_congr fun k => ?_
  rw [rankLayer, E_push]
  refine Eq.trans (E_congr _ (fun e => congrArg f (first_rotate e p k))) ?_
  exact E_perm (Equiv.mulLeft p) (fun t => f (t (chooseFirst 1 k t)))

theorem priority_cost (a : Law (Fin n)) (p : Perm (Fin n)) :
    (symmetric a).cost (priority p) = (profile a).H := by
  rw [Model.cost, ← priority_profile a p, H_perm]

/-- Given any legal f, put its most frequent labels first. The resulting priority
assignment has cost H(profile a) and no larger entropy than f. -/
theorem symmetric_minimal (a : Law (Fin n)) {f : SymRec n → Fin n}
    (hf : (symmetric a).legal f) : (profile a).H ≤ (symmetric a).cost f := by
  let w := (symmetric a).w
  let q := w.push f
  let e := Tuple.sortDesc q.mass
  rw [← priority_cost a e.symm]
  refine improve w f (priority e.symm) ?_
  intro c
  have h : e.symm (priority e.symm c) ≤ e.symm (f c) :=
    first_le (block_ne c.2 c.1) e.symm (hf c)
  have hs : Antitone (q.mass ∘ e) := Tuple.antitone_sortDesc q.mass
  have h' := hs h
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
  exact h'

theorem symmetric_values (a : Law (Fin n)) :
    (symmetric a).M = (profile a).H ∧ (symmetric a).Hstar = (profile a).H := by
  let z := symmetric a
  have hM : (profile a).H ≤ z.M := by
    obtain ⟨g,hg,he⟩ := z.fixed_attained
    rw [← he]
    exact symmetric_minimal a hg
  have hd : ∀ c, (flat (Perm (Fin n))).push (fun p => priority p c) = z.row c := fun _ => rfl
  have hstar : z.Hstar ≤ (profile a).H := by
    have h := z.Hstar_le_seed (flat (Perm (Fin n))) priority hd
    change z.Hstar ≤ (flat _).E (fun p => z.cost (priority p)) at h
    simpa only [z, priority_cost, E_const] using h
  exact ⟨le_antisymm (z.M_le_Hstar.trans hstar) hM, le_antisymm hstar (hM.trans z.M_le_Hstar)⟩

namespace Model
variable {C : Type} [Fintype C] (m : Model C n)

/-- One symmetric system realizes the same entire guess curve and both minima. -/
theorem simultaneous_sharp [NeZero n] :
    ∃ z : Model (SymRec n) n,
      z.Q = m.Q ∧ z.marginal = flat (Fin n) ∧ z.b = m.b ∧
      z.M = m.b.H ∧ z.Hstar = m.b.H ∧
      z.marginal.H - z.M = Real.log n - m.b.H ∧
      z.marginal.H - z.Hstar = Real.log n - m.b.H := by
  let z := symmetric m.alpha
  have hQ : z.Q = m.Q := funext fun j => (symmetric_Q m.alpha j).trans (m.Q_mixture j).symm
  have hb : z.b = m.b := by
    ext j
    rw [z.b_formula, m.b_formula, hQ]
  have hp : z.marginal = flat (Fin n) := symmetric_marginal _
  obtain ⟨hM,hS⟩ := symmetric_values m.alpha
  have hH : z.marginal.H = Real.log n := by rw [hp, H_flat, Fintype.card_fin]
  refine ⟨z,hQ,hp,hb,hM,hS,?_,?_⟩
  · rw [hH, show z.M = m.b.H from hM]
  · rw [hH, show z.Hstar = m.b.H from hS]

end Model
end RankRead
