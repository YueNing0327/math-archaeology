/-
SPDX-License-Identifier: Apache-2.0
Group clock outcomes by a finite measurable partition. The projected score
is valid, and equality in its score test identifies the winner law.
-/
import MaxStable

open Finset MeasureTheory RankRead RankRead.Law SoftPrice
noncomputable section
namespace DualClock

variable {n : ℕ} {U : Type} [Fintype U]

def ties (q : Law (Fin n)) (ω : Sample n) :=
  (active q).filter (fun i => best q ω = Real.log (q.mass i) + ω i)

theorem ties_ne (q : Law (Fin n)) (ω : Sample n) : (ties q ω).Nonempty := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (active_ne q) (fun i => Real.log (q.mass i) + ω i)
  exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

def winner (q : Law (Fin n)) (ω : Sample n) := (ties q ω).min' (ties_ne q ω)

theorem winner_exact (q : Law (Fin n)) (ω : Sample n) :
    0 < q.mass (winner q ω) ∧
    best q (G ω) = Real.log (q.mass (winner q ω)) + G ω (winner q ω) := by
  have h := mem_filter.mp ((ties q ω).min'_mem (ties_ne q ω))
  refine ⟨(mem_filter.mp h.1).2,?_⟩
  rw [centered_best, show best q ω = _ from h.2]
  unfold G winner
  ring

theorem winner_cell (q : Law (Fin n)) (i : Fin n) :
    MeasurableSet {ω | winner q ω = i} := by
  have hcell (j) : MeasurableSet {ω | j ∈ ties q ω} := by
    by_cases hj : j ∈ active q
    · simpa only [ties,mem_filter,hj,true_and,Pi.add_apply] using
        measurableSet_eq_fun (continuous_best q).measurable
          (measurable_const.add (measurable_pi_apply j))
    · simp [ties,hj]
  have he : {ω | winner q ω = i} = {ω | i ∈ ties q ω} ∩
      ⋂ j : Fin n, {ω | j ∈ ties q ω → i ≤ j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro rfl
      exact ⟨min'_mem _ _,fun j hj => min'_le _ _ hj⟩
    · rintro ⟨hi,hl⟩
      exact le_antisymm (min'_le _ _ hi) (hl _ (min'_mem _ _))
  rw [he]
  refine (hcell i).inter (MeasurableSet.iInter fun j => ?_)
  by_cases hj : i ≤ j
  · simp [hj]
  · simpa only [hj,imp_false] using! (hcell j).compl

structure Partition (n : ℕ) (U : Type) where
  code : Sample n → U
  measurable : ∀ u, MeasurableSet {ω | code ω = u}

namespace Partition
variable (P : Partition n U)

def law := fibres (clock n) P.code P.measurable

def score (u : U) (i : Fin n) :=
  (∫ ω in {ω | P.code ω = u}, G ω i ∂clock n) / P.law.mass u

theorem aggregate (a : U → Sample n → ℝ) (ha : ∀ u, Integrable (a u) (clock n)) :
    Integrable (fun ω => a (P.code ω) ω) (clock n) ∧
    (∫ ω, a (P.code ω) ω ∂clock n) =
    ∑ u, ∫ ω in {ω | P.code ω = u}, a u ω ∂clock n := by
  classical
  let b := fun u => {ω | P.code ω = u}.indicator (a u)
  have hi (u) : Integrable (b u) (clock n) := (ha u).indicator (P.measurable u)
  have h (ω) : a (P.code ω) ω = ∑ u, b u ω := by simp [b,Set.indicator]
  simp_rw [h]
  refine ⟨integrable_finsetSum univ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact sum_congr rfl fun i _ => integral_indicator (P.measurable i)

theorem mass_score (u : U) (i : Fin n) :
    P.law.mass u * P.score u i =
      ∫ ω in {ω | P.code ω = u}, G ω i ∂clock n := by
  by_cases h : P.law.mass u = 0
  · have hz : clock n {ω | P.code ω = u} = 0 := by
      change (clock n {ω | P.code ω = u}).toReal = 0 at h
      exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)
    rw [h,zero_mul,setIntegral_measure_zero _ hz]
  · exact mul_div_cancel₀ _ h

theorem score_integral (f : U → Fin n) :
    P.law.E (fun u => P.score u (f u)) =
      ∫ ω, G ω (f (P.code ω)) ∂clock n := by
  rw [(P.aggregate (fun u ω => G ω (f u)) (fun u => G_int _)).2]
  exact sum_congr rfl fun u _ => P.mass_score _ _

theorem weighted_read (q : Law (Fin n)) (f : U → Fin n) :
    Integrable (fun ω => Real.log (q.mass (f (P.code ω))) + G ω (f (P.code ω))) (clock n) ∧
    P.law.E (fun u => Real.log (q.mass (f u)) + P.score u (f u)) =
    ∫ ω, Real.log (q.mass (f (P.code ω))) + G ω (f (P.code ω)) ∂clock n := by
  obtain ⟨hi,he⟩ := integral_fibres (clock n) P.code P.measurable
    (fun u => Real.log (q.mass (f u)))
  have hj := (P.aggregate (fun u ω => G ω (f u)) (fun u => G_int _)).1
  refine ⟨hi.add hj,?_⟩
  rw [E_add,P.score_integral,integral_add hi hj,he]
  rfl

theorem test : Test P.law P.score := by
  intro q
  have hex (u) : ∃ i ∈ active q, best q (P.score u) = Real.log (q.mass i) + P.score u i :=
    exists_mem_eq_sup' (active_ne q) _
  choose f hf he using hex
  obtain ⟨hi,hi'⟩ := P.weighted_read q f
  simp only [he]
  rw [hi']
  refine (integral_mono hi (best_integrable q) ?_).trans (best_zero q).le
  intro ω
  exact best_ge _ _ _ (mem_filter.mp (hf (P.code ω))).2

/-- Equality forces the exact marginal. No derivative under an expectation,
and no assertion about the absence of ties, is needed. -/
theorem winner_law (q : Law (Fin n)) (f : U → Fin n)
    (hf : ∀ ω, f (P.code ω) = winner q ω) :
    P.law.push f = q ∧ P.law.E (fun u => P.score u (f u)) = q.H := by
  let b := P.law.push f
  have hd : Dominates q b := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := push_active (w := P.law) (g := f) hi
    have hu' : (clock n).real {ω | P.code ω = u} ≠ 0 := hu.ne'
    have hn : ({ω | P.code ω = u} : Set (Sample n)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at hu'
      simp at hu'
    obtain ⟨ω,hω⟩ := hn
    rw [← show P.code ω = u from hω,hf]
    exact (winner_exact q ω).1
  have he : P.law.E (fun u => Real.log (q.mass (f u)) + P.score u (f u)) = 0 := by
    rw [(P.weighted_read q f).2]
    simp only [hf,← (winner_exact q _).2,best_zero]
  rw [E_add,← E_push P.law f (fun i => Real.log (q.mass i))] at he
  have hg := (test_iff _ _).mp P.test f
  have hc := cross_lower hd
  change _ ≤ b.H at hg
  change b.E (fun i => Real.log (q.mass i)) + _ = 0 at he
  have heq : b = q := (cross_equal hd).mp
    (le_antisymm hc (by unfold cross;linarith only [hg,he]))
  rw [heq] at he
  exact ⟨heq,by unfold H; linarith only [he]⟩

end Partition
end DualClock
