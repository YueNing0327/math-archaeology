/-
SPDX-License-Identifier: Apache-2.0
Finite list systems, attainment and the lower envelope of affine prices.
All label and record types are arbitrary finite types, not fixed dimensions.
-/
import Fractional
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Function

open Finset RankRead RankRead.Law
noncomputable section
namespace SoftPrice

structure System (C X : Type) [Fintype C] where
  w : Law C
  positive : ∀ c, 0 < w.mass c
  menu : C → Finset X
  available : ∀ c, (menu c).Nonempty

variable {C X : Type} [Fintype C] [Fintype X]
abbrev Rows (C X : Type) [Fintype X] := C → Law X

def sure [DecidableEq X] (x : X) : Law X where
  mass y := if x = y then 1 else 0
  nonneg y := by split <;> simp
  total := by simp

theorem sure_E [DecidableEq X] (x : X) (f : X → ℝ) : (sure x).E f = f x := by
  simp [E,sure]

theorem sure_H [DecidableEq X] (x : X) : (sure x).H = 0 := by
  rw [H,sure_E]
  simp [sure]

namespace System
variable (s : System C X)

def legal (f : C → X) := ∀ c, f c ∈ s.menu c

def allowed (r : Rows C X) := ∀ c x, 0 < (r c).mass x → x ∈ s.menu c

def inputNoise (r : Rows C X) := s.w.E (fun c => (r c).H)

def marginal (r : Rows C X) := s.w.mix r

def cost (θ : ℝ) (r : Rows C X) := (s.marginal r).H - (1-θ)*s.inputNoise r

def price (θ : ℝ) := sInf {v | ∃ r, s.allowed r ∧ s.cost θ r = v}

def Optimal (θ : ℝ) (r : Rows C X) := s.allowed r ∧ s.cost θ r = s.price θ

theorem objective (θ : ℝ) (r : Rows C X) :
    s.cost θ r = ((s.marginal r).H - s.inputNoise r) + θ * s.inputNoise r := by
  rw [cost]
  ring

theorem noise_nonneg (r : Rows C X) : 0 ≤ s.inputNoise r :=
  (s.w.E_const 0).symm.le.trans (s.w.E_mono fun c _ => (r c).H_nonneg)

theorem legal_rows [DecidableEq X] {f : C → X} (hf : s.legal f) :
    s.allowed (fun c => sure (f c)) := by
  intro c x hx
  by_cases h : f c = x
  · exact h ▸ hf c
  · simp only [sure,ite_eq_right h,lt_self_iff_false] at hx

theorem fixed_cost [DecidableEq X] (θ : ℝ) (f : C → X) :
    s.cost θ (fun c => sure (f c)) = (s.w.push f).H := by
  have he : s.marginal (fun c => sure (f c)) = s.w.push f := by
    refine by_E fun g => ?_
    simp only [marginal,E_mix,E_push,sure_E]
  simp only [cost,he,inputNoise,sure_H,E_const,mul_zero,sub_zero]

omit [Fintype X] in
theorem exists_legal : ∃ f, s.legal f := by
  choose f hf using s.available
  exact ⟨f,hf⟩

section Compact
variable [DecidableEq X]

def poly : Set (C → X → ℝ) :=
  (Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc 0 1) ∩
  ⋂ c : C, ({u | ∑ x, u c x = 1} ∩ ⋂ x : X, {u | x ∈ s.menu c ∨ u c x = 0})

def potential (θ : ℝ) (u : C → X → ℝ) :=
  -(∑ x, (s.w.E (fun c => u c x)) * Real.log (s.w.E (fun c => u c x))) -
  (1-θ)*s.w.E (fun c => -(∑ x, u c x * Real.log (u c x)))

theorem compact_poly : IsCompact s.poly := by
  apply IsCompact.inter_right (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  refine isClosed_iInter fun c => IsClosed.inter ?_ (isClosed_iInter fun x => ?_)
  · exact isClosed_eq (continuous_finsetSum _ fun x _ =>
      (continuous_apply x).comp (continuous_apply c)) continuous_const
  · by_cases hx : x ∈ s.menu c
    · simp [hx]
    · simp only [hx,false_or]
      exact isClosed_eq ((continuous_apply x).comp (continuous_apply c)) continuous_const

omit [DecidableEq X] in
theorem continuous_potential (θ : ℝ) : Continuous (s.potential θ) := by
  have hc (c : C) (x : X) : Continuous (fun u : C → X → ℝ => u c x) :=
    (continuous_apply x).comp (continuous_apply c)
  have he (x : X) : Continuous (fun u : C → X → ℝ => s.w.E (fun c => u c x)) :=
    continuous_finsetSum _ fun c _ => continuous_const.mul (hc c x)
  exact (continuous_finsetSum _ (fun x _ => Real.continuous_mul_log.comp (he x))).neg.sub
    (continuous_const.mul (continuous_finsetSum _ fun c _ => continuous_const.mul
      (continuous_finsetSum _ fun x _ => Real.continuous_mul_log.comp (hc c x)).neg))

omit [DecidableEq X] in
theorem mem_poly {r : Rows C X} (hr : s.allowed r) :
    (fun c => (r c).mass) ∈ s.poly := by
  refine ⟨?_,Set.mem_iInter.mpr fun c => ⟨(r c).total, Set.mem_iInter.mpr fun x => ?_⟩⟩
  · intro c _ x _
    exact ⟨(r c).nonneg x, (single_le_sum (fun y _ => (r c).nonneg y) (mem_univ x)).trans
      (r c).total.le⟩
  · exact ((r c).nonneg x).eq_or_lt.elim (fun h => Or.inr h.symm)
      (fun h => Or.inl (hr c x h))

theorem minimum (θ : ℝ) : ∃ r, s.allowed r ∧
    ∀ q, s.allowed q → s.cost θ r ≤ s.cost θ q := by
  obtain ⟨f,hf⟩ := s.exists_legal
  obtain ⟨u,hu,hmin⟩ := s.compact_poly.exists_isMinOn
    ⟨_,s.mem_poly (s.legal_rows hf)⟩ (s.continuous_potential θ).continuousOn
  let r := fun c => (⟨u c,fun x => (hu.1 c (Set.mem_univ _) x (Set.mem_univ _)).1,
    (Set.mem_iInter.mp hu.2 c).1⟩ : Law X)
  have hr : s.allowed r := by
    intro c x hx
    exact (Set.mem_iInter.mp (Set.mem_iInter.mp hu.2 c).2 x).resolve_right hx.ne'
  exact ⟨r,hr,fun q hq => hmin (s.mem_poly hq)⟩

end Compact

theorem attained (θ : ℝ) : ∃ r, s.Optimal θ r := by
  classical
  obtain ⟨r,hr,hmin⟩ := s.minimum θ
  refine ⟨r,hr,Eq.symm (IsLeast.csInf_eq ?_)⟩
  refine ⟨⟨r,hr,rfl⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hmin q hq

theorem price_le (θ : ℝ) {r : Rows C X} (hr : s.allowed r) : s.price θ ≤ s.cost θ r := by
  classical
  obtain ⟨q,_,hmin⟩ := s.minimum θ
  have hlower : BddBelow {v | ∃ p, s.allowed p ∧ s.cost θ p = v} := by
    refine ⟨s.cost θ q,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact hmin p hp
  exact csInf_le hlower ⟨r,hr,rfl⟩

theorem monotone : Monotone s.price := by
  classical
  intro θ η h
  obtain ⟨r,hr,he⟩ := s.attained η
  rw [← he]
  refine (s.price_le θ hr).trans ?_
  rw [objective,objective]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h (s.noise_nonneg _))

theorem concave : ConcaveOn ℝ Set.univ s.price := by
  classical
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨r,hr,he⟩ := s.attained (a*x+b*y)
  rw [← he]
  refine (add_le_add (mul_le_mul_of_nonneg_left (s.price_le x hr) ha)
    (mul_le_mul_of_nonneg_left (s.price_le y hr) hb)).trans (le_of_eq ?_)
  simp only [objective]
  linear_combination ((s.marginal r).H - s.inputNoise r) * hab

theorem noise_derivative {θ d : ℝ} (hd : HasDerivAt s.price d θ) {r : Rows C X}
    (hr : s.Optimal θ r) : s.inputNoise r = d := by
  have h : IsLocalMin (fun t => s.cost t r - s.price t) θ :=
    Filter.Eventually.of_forall fun t => by
      dsimp only
      rw [hr.2,sub_self]
      exact sub_nonneg.mpr (s.price_le t hr.1)
  have hc : HasDerivAt (fun t => s.cost t r) (s.inputNoise r) θ := by
    simp only [objective]
    simpa using (((hasDerivAt_id' θ).mul_const (s.inputNoise r)).const_add
      ((s.marginal r).H - s.inputNoise r))
  exact sub_eq_zero.mp (h.hasDerivAt_eq_zero (hc.sub hd))

end System
end SoftPrice
