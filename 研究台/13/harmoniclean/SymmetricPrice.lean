/-
SPDX-License-Identifier: Apache-2.0
Exact fractional and deterministic prices of finite permutation-symmetric lists.
-/
import FiniteInverse

open Finset
noncomputable section
namespace RankRead.Model
open Law HarmonicMenu
variable {C : Type} [Fintype C] {n : ℕ} [NeZero n] (m : Model C n)

theorem hit_flat (c : C) : m.hit (flat (Fin n)) c = (m.menu c).card / (n : ℝ) := by
  simp only [hit,supportCost,flat,Fintype.card_fin,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]

def uniformRows := ∀ c x, (m.row c).mass x =
  if x ∈ m.menu c then 1 / ((m.menu c).card : ℝ) else 0

theorem relative_hit (hr : m.uniformRows) (q : Law (Fin n)) (c : C) :
    m.hit q c / m.hit (flat (Fin n)) c = n * (m.row c).E q.mass := by
  unfold uniformRows at hr
  have he : (m.row c).E q.mass = (1 / ((m.menu c).card : ℝ)) * m.hit q c := by
    simp only [E,hr,ite_mul,zero_mul,sum_ite_mem,univ_inter,← mul_sum,hit,supportCost]
  rw [he,hit_flat,div_div_eq_mul_div]
  ring

theorem relative_hit_one (hr : m.uniformRows) (hp : m.marginal = flat (Fin n))
    (q : Law (Fin n)) : m.w.E (fun c => m.hit q c / m.hit (flat (Fin n)) c) = 1 := by
  have he : m.w.mix m.row = flat (Fin n) := hp
  simp only [m.relative_hit hr, E_mul, ← E_mix, he]
  have hn : 0 < (n : ℝ) := by exact_mod_cast npos n
  simp only [flat,E,Fintype.card_fin,← mul_sum,total,mul_one,mul_one_div_cancel hn.ne']

/-- Uniform conditionals and a uniform marginal force the uniform reference to
be optimal in (3). No transitivity assumption on the lists is required. -/
theorem uniform_optimal (hw : m.positive) (hr : m.uniformRows)
    (hp : m.marginal = flat (Fin n)) : m.F = m.charge (flat (Fin n)) := by
  obtain ⟨q,hq,he,_⟩ := m.equation_three hw
  have hg (c) : - Real.log (m.hit (flat (Fin n)) c) - -Real.log (m.hit q c) ≤
      m.hit q c / m.hit (flat (Fin n)) c - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq c) (m.flat_covers c))
    rw [Real.log_div (hq c).ne' (m.flat_covers c).ne'] at h
    linarith only [h]
  have h := m.w.E_mono (f := fun c => - Real.log (m.hit (flat (Fin n)) c) -
      -Real.log (m.hit q c)) (g := fun c => m.hit q c / m.hit (flat (Fin n)) c - 1)
      (fun c _ => hg c)
  rw [E_sub,E_sub,relative_hit_one m hr hp,E_const,sub_self] at h
  exact le_antisymm (m.F_le_charge hw m.flat_covers) (he.symm ▸ sub_nonpos.mp h)

end RankRead.Model

namespace HarmonicMenu
open RankRead RankRead.Law

variable {n : ℕ} [NeZero n]

def price (k : Fin n) := Real.log ((n : ℝ) / (k.val + 1 : ℝ))

def family (a : Law (Fin n)) := (symmetric a).positivePart

omit [NeZero n] in
theorem family_rows (a : Law (Fin n)) : (family a).uniformRows := by
  intro c x
  have he : (family a).menu c = block c.val.2 c.val.1 := by
    ext y
    rw [Model.mem_menu]
    rfl
  rw [he,block_card,Nat.cast_add,Nat.cast_one]
  exact uniformList_mass c.val.2 c.val.1 x

omit [NeZero n] in
theorem family_pos (a : Law (Fin n)) : (family a).positive := fun c => c.property

theorem family_F (a : Law (Fin n)) : (family a).F = a.E price := by
  have hm : (family a).marginal = flat (Fin n) :=
    (symmetric a).active_marginal.trans (symmetric_marginal _)
  rw [(family a).uniform_optimal (family_pos a) (family_rows a) hm]
  have hmenu (c) : (family a).menu c = block c.val.2 c.val.1 := by
    ext x
    rw [Model.mem_menu]
    rfl
  calc
    _ = (family a).w.E (fun c => price c.val.1) := by
      refine E_congr _ fun c => ?_
      rw [(family a).hit_flat,hmenu,block_card,Nat.cast_add,Nat.cast_one,
        price,← Real.log_inv,inv_div]
    _ = (symmetric a).w.E (fun c => price c.1) := (symmetric a).active_E (fun c => price c.1)
    _ = _ := by simp only [symmetric,E_pair,E_const]

omit [NeZero n] in
theorem family_M (a : Law (Fin n)) : (family a).M = (profile a).H := by
  let m := symmetric a
  have hM : (family a).M ≤ m.M := by
    obtain ⟨f,hf,he⟩ := m.fixed_attained
    let g := fun c : m.Active => f c.val
    have hg : (family a).legal g := fun c => hf c.val
    have hs : (family a).w.push g = m.w.push f := by
      apply by_E
      intro u
      rw [E_push,E_push]
      exact m.active_E (fun c => u (f c))
    refine ((family a).M_le hg).trans (le_of_eq ?_)
    rw [Model.cost,hs,← he]
    rfl
  exact (le_antisymm hM m.active_M).trans (symmetric_values a).1

theorem finite_realization {l : ℝ} (hl : 0 ≤ l) :
    (family (sizes n hl)).F = (sizes n hl).E price ∧
    (family (sizes n hl)).M = l * average (thermal n l) + Real.log (part n l) := by
  rw [family_F,family_M,profile_sizes,thermal_entropy]
  exact ⟨rfl,rfl⟩

end HarmonicMenu
