/-
SPDX-License-Identifier: Apache-2.0
The maximum over the actual finite transportation polytope is attained.
The reference and the peeled table now give the two lower guarantees.
-/
import Reinsert
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

open Finset
noncomputable section
namespace Peel

private theorem closed_all {A V : Type} [TopologicalSpace V] {p : A → V → Prop}
    (h : ∀ a, IsClosed {x | p a x}) : IsClosed {x | ∀ a, p a x} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter h

namespace Model
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {X : J → Type} [∀ j, Fintype (X j)]
  (B : Model I X)

def M : ℝ := sSup {z | ∃ R, B.Fits R ∧ conditional R = z}

omit [Fintype J] [Fintype I] [DecidableEq J] [∀ j, Fintype (X j)] in
private theorem entry (i : I) (c : Cells X) :
    Continuous (fun R : Table I X => R i c) :=
  (continuous_apply c).comp (continuous_apply i)

theorem compact : IsCompact {R | B.Fits R} := by
  have cls : IsClosed {R | B.Fits R} := by
    let A := {R : Table I X | ∀ i c, 0 ≤ R i c}
    let U := {R : Table I X | ∀ i, ∑ c, R i c = B.p i}
    let V := {R : Table I X | ∀ i j (g : X j → ℝ),
      (∑ c, R i c * g (c j)) = B.p i * ∑ a, B.P i j a * g a}
    have e : {R | B.Fits R} = A ∩ U ∩ V := by
      ext R
      exact ⟨fun h => ⟨⟨h.nn,h.row⟩,h.test⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [e]
    have hA : IsClosed A := closed_all fun i => closed_all fun c =>
      isClosed_le continuous_const (entry i c)
    have hU : IsClosed U := closed_all fun i =>
      isClosed_eq (continuous_finsetSum _ fun c _ => entry i c) continuous_const
    have hV : IsClosed V := closed_all fun i => closed_all fun j => closed_all fun g =>
      isClosed_eq (continuous_finsetSum _ fun c _ => (entry i c).mul continuous_const)
        continuous_const
    exact (hA.inter hU).inter hV
  apply (isCompact_Icc (a := (0 : Table I X)) (b := 1)).of_isClosed_subset cls
  intro R h
  refine ⟨h.nn,fun i c => ?_⟩
  calc
    _ ≤ ∑ b, R i b := single_le_sum (fun _ _ => h.nn _ _) (mem_univ c)
    _ = B.p i := h.row _
    _ ≤ ∑ j, B.p j := single_le_sum (fun _ _ => B.hp _) (mem_univ i)
    _ = _ := B.total

theorem continuous_conditional : Continuous (conditional (I := I) (X := X)) := by
  unfold conditional ent
  apply Continuous.sub
  · refine continuous_finsetSum _ fun i _ => Continuous.neg ?_
    exact continuous_finsetSum _ fun c _ => Real.continuous_mul_log.comp (entry i c)
  · apply Continuous.neg
    exact continuous_finsetSum _ fun c _ => Real.continuous_mul_log.comp
      (continuous_finsetSum _ fun i _ => entry i c)

/-- No compactness or optimizer is assumed as part of the data. -/
theorem maximum : IsGreatest {z | ∃ R, B.Fits R ∧ conditional R = z} B.M := by
  obtain ⟨R,h,m⟩ := B.compact.exists_isMaxOn ⟨B.Q,B.feasible⟩
    continuous_conditional.continuousOn
  have a : IsGreatest {z | ∃ R, B.Fits R ∧ conditional R = z} (conditional R) := by
    refine ⟨⟨R,h,rfl⟩,?_⟩
    rintro z ⟨S,t,rfl⟩
    exact m t
  rw [M,a.csSup_eq]
  exact a

theorem le_M {R : Table I X} (h : B.Fits R) : conditional R ≤ B.M :=
  B.maximum.2 ⟨R,h,rfl⟩

theorem M_le {z : ℝ} (h : ∀ R, B.Fits R → conditional R ≤ z) : B.M ≤ z := by
  obtain ⟨R,hR,e⟩ := B.maximum.1
  exact e ▸ h R hR

/-- Sharp lower half of PairOracle (6), including the endpoint eps = 1. -/
theorem peeling :
    divg B.u B.nu ≤ (1-B.eps) * divg B.rho B.nu ∧
    (1-B.eps) * divg B.rho B.nu ≤ B.M - B.eta :=
  ⟨B.original_lower, B.lower_at_star.trans (sub_le_sub (B.le_M B.star_fits) le_rfl)⟩

theorem full (h : B.eps = 1) : B.u = B.nu ∧ B.rho = B.nu ∧ B.M = B.eta ∧ B.eta = ent B.p := by
  have score (i : I) (c : Cells X) :
      B.Q i c * (Real.log (B.Q i c) - Real.log (B.nu c)) =
        B.Q i c * Real.log (B.p i) := by
    rw [B.full_product h]
    by_cases t : B.p i = 0
    · simp [t]
    rw [Real.log_mul t (B.nu_pos c).ne',add_sub_cancel_right]
  have eq := B.feasible.fixed_score
  simp only [score,← sum_mul,B.feasible.row] at eq
  have e : B.eta = ent B.p := by unfold ent; linarith only [eq]
  have z := B.peeling.2
  rw [h,sub_self,zero_mul] at z
  exact ⟨B.u_full h,funext fun c => by rw [rho,ite_eq_left h],
    le_antisymm ((B.M_le fun _ t => t.upper).trans e.ge) (sub_nonneg.mp z),e⟩

theorem equality_forces :
    B.M - B.eta = (1-B.eps) * divg B.rho B.nu →
    B.FlatOnChange ∧ conditional B.star = B.M := by
  intro e
  have h := B.le_M B.star_fits
  have l := B.lower_at_star
  exact ⟨B.star_exact.mp (by linarith only [e,h,l]),by linarith only [e,h,l]⟩

end Model
end Peel
