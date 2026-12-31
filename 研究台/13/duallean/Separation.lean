/-
SPDX-License-Identifier: Apache-2.0
No duality gap for finite shared-seed entropy. A point below the optimum is
strictly separated from the convex hull of assignment graphs and costs.
-/
import ScoreTest
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

open Finset RankRead RankRead.Law
noncomputable section
namespace DualClock

abbrev Space (C : Type) (n : ℕ) := Scores C n × ℝ

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}

def basis (c : C) (x : Fin n) : Space C n :=
  (Pi.single c (Pi.single x 1),0)

def coef (L : Space C n →L[ℝ] ℝ) (c : C) (x : Fin n) := L (basis c x)

def vertical (L : Space C n →L[ℝ] ℝ) := L (0,1)

theorem decode (L : Space C n →L[ℝ] ℝ) (P : Scores C n) (t : ℝ) :
    L (P,t) = ∑ c, ∑ x, P c x * coef L c x + t * vertical L := by
  have he : (P,t) = (∑ c, ∑ x, P c x • basis c x) + t • (0,1) := by
    apply Prod.ext
    · funext i j
      simp [Prod.fst_sum,Finset.sum_apply,basis,Pi.single_apply]
    · simp [Prod.snd_sum,basis]
  rw [he,map_add]
  simp only [map_sum,map_smul,smul_eq_mul,coef,vertical]

end DualClock

namespace RankRead.Model
open DualClock
variable {C : Type} [Fintype C] {n : ℕ} (m : Model C n)

def point (f : C → Fin n) : Space C n :=
  ((fun c x => if f c = x then 1 else 0),m.cost f)

def target (t : ℝ) : Space C n := ((fun c => (m.row c).mass),t)

variable [DecidableEq C]

theorem hull_lower {t : ℝ} (ht : m.target t ∈ convexHull ℝ (Set.range m.point)) :
    m.Hstar ≤ t := by
  obtain ⟨I,hI,w,z,hw,h₁,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp ht
  choose F hF using hz
  let d : Law I := ⟨w,hw,h₁⟩
  have hr : m.realizes d F := by
    intro c
    ext x
    have h := congrArg (fun a : Space C n => a.1 c x) he
    simp only [Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,← hF,
      point,target] at h
    exact h
  have h := congrArg Prod.snd he
  simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,← hF,point,target] at h
  exact (m.Hstar_le_seed d F hr).trans h.le

theorem optimum_mem : m.target m.Hstar ∈ convexHull ℝ (Set.range m.point) := by
  obtain ⟨d,hd,he⟩ := m.Hstar_attained
  refine mem_convexHull_of_exists_fintype d.mass m.point d.nonneg d.total
    (fun f => Set.mem_range_self f) ?_
  apply Prod.ext
  · funext c x
    simp only [Prod.fst_sum,Finset.sum_apply,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,point,target]
    exact congrArg (fun q : Law (Fin n) => q.mass x) (hd c)
  · simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,point,target]
    exact he

theorem dual_approx (hw : ∀ c, 0 < m.w.mass c) {t : ℝ} (ht : t < m.Hstar) :
    ∃ Y, Valid m.w Y ∧ t < m.earned Y := by
  have hn : m.target t ∉ convexHull ℝ (Set.range m.point) :=
    fun h => ht.not_ge (m.hull_lower h)
  obtain ⟨L,b,hlt,hgt⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ _) ((Set.finite_range m.point).isClosed_convexHull ℝ) hn
  let k := vertical L
  have hv : 0 < k := by
    have he := hlt.trans (hgt _ m.optimum_mem)
    rw [target,target,decode,decode,add_lt_add_iff_left] at he
    exact pos_of_mul_pos_right (sub_pos.mpr he |>.trans_eq (sub_mul _ _ _).symm) (sub_pos.mpr ht).le
  let Y := fun c x => (b - coef L c x / m.w.mass c) / k
  have hy (c x) : m.w.mass c * Y c x * k = m.w.mass c * b - coef L c x := by
    unfold Y
    rw [mul_assoc,div_mul_cancel₀ _ hv.ne',mul_sub,mul_div_cancel₀ _ (hw c).ne']
  have hs : ∑ c, m.w.mass c * b = b := m.w.E_const _
  refine ⟨Y,?_,?_⟩
  · intro f
    have hl := hgt (m.point f) (subset_convexHull ℝ _ (Set.mem_range_self f))
    rw [point,decode] at hl
    simp only [ite_mul,zero_mul,one_mul,Fintype.sum_ite_eq] at hl
    apply (mul_le_mul_iff_left₀ hv).mp
    rw [E,sum_mul]
    simp only [hy,sum_sub_distrib,hs]
    change b - _ ≤ m.cost f * vertical L
    linarith only [hl]
  · have hr : m.earned Y * k = b - ∑ c, ∑ x, (m.row c).mass x * coef L c x := by
      rw [earned,E,sum_mul,← hs,← sum_sub_distrib]
      refine sum_congr rfl fun c _ => ?_
      calc
        _ = ∑ x, (m.row c).mass x * (m.w.mass c * Y c x * k) := by
          rw [E,mul_sum,sum_mul]
          exact sum_congr rfl fun _ _ => by ring
        _ = _ := by
          simp only [hy,mul_sub,sum_sub_distrib,← sum_mul,total,one_mul]
    rw [target,decode] at hlt
    apply (mul_lt_mul_iff_left₀ hv).mp
    rw [hr]
    change t * vertical L < _
    linarith only [hlt]

end RankRead.Model
