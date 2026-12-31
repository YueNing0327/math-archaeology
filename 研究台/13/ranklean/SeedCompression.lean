/-
SPDX-License-Identifier: Apache-2.0
Why arbitrary independent probability-space seeds compress exactly to the finite polytope.
-/
import Extrema
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Finset
noncomputable section
namespace RankRead
open Law

section Integration
variable {U : Type*} [MeasurableSpace U] {A : Type} [Fintype A]

/-- No finite-support assumption on the source of the seed. -/
theorem integral_fibres (μ : Measure U) [IsProbabilityMeasure μ]
    (F : U → A) (hF : ∀ a, MeasurableSet {u | F u = a}) (g : A → ℝ) :
    Integrable (fun u => g (F u)) μ ∧ (∫ u, g (F u) ∂μ) = ∑ a, μ.real {u | F u = a} * g a := by
  classical
  let s := fun a => {u | F u = a}
  let h := fun a => (s a).indicator (fun _ => g a)
  have he (u) : g (F u) = ∑ a, h a u := by
    simp [h,s,Set.indicator]
  have hi (a) : Integrable (h a) μ := (integrable_const _).indicator (hF a)
  simp_rw [he]
  refine ⟨integrable_finsetSum univ (fun a _ => hi a), ?_⟩
  rw [integral_finsetSum univ (fun a _ => hi a)]
  exact sum_congr rfl fun a _ => integral_indicator_const _ (hF a)

def fibres (μ : Measure U) [IsProbabilityMeasure μ] (F : U → A)
    (hF : ∀ a, MeasurableSet {u | F u = a}) : Law A where
  mass a := μ.real {u | F u = a}
  nonneg _ := measureReal_nonneg
  total := by
    simpa only [integral_const, probReal_univ, one_smul, mul_one] using
      (integral_fibres μ F hF (fun _ => 1)).2.symm

theorem event_fibres (μ : Measure U) [IsProbabilityMeasure μ] (F : U → A)
    (hF : ∀ a, MeasurableSet {u | F u = a}) (P : A → Prop) [DecidablePred P]
    (hP : MeasurableSet {u | P (F u)}) :
    (fibres μ F hF).E (fun a => if P a then 1 else 0) = μ.real {u | P (F u)} := by
  refine (integral_fibres μ F hF (fun a => if P a then 1 else 0)).2.symm.trans ?_
  rw [← integral_indicator_one hP]
  congr 1
  funext u
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

/-- A finite seed law as an actual probability measure on a discrete space. -/
def atomic [MeasurableSpace A] (d : Law A) : Measure A :=
  ∑ a, ENNReal.ofReal (d.mass a) • Measure.dirac a

instance [MeasurableSpace A] (d : Law A) : IsProbabilityMeasure (atomic d) where
  measure_univ := by
    rw [atomic, sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => d.nonneg a), d.total, ENNReal.ofReal_one]

theorem atomic_mass [MeasurableSpace A] [MeasurableSingletonClass A] (d : Law A) (x : A) :
    (atomic d).real {a | a = x} = d.mass x := by
  classical
  rw [measureReal_def, atomic, sum_apply]
  simp only [smul_apply, Measure.dirac_apply, smul_eq_mul, Set.indicator,
    Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq',
    ENNReal.toReal_ofReal (d.nonneg x)]

end Integration

namespace Model
variable {n : ℕ} {C : Type} [Fintype C] [DecidableEq C] (m : Model C n)

/-- Merge a general seed by its full assignment. Row probabilities and conditional
entropy are preserved exactly. Independence means that the same μ is used for all rows. -/
theorem compress_seed {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (F : U → C → Fin n) (hm : ∀ c x, MeasurableSet {u | F u c = x})
    (hp : ∀ c x, μ.real {u | F u c = x} = (m.row c).mass x) :
    Integrable (fun u => m.cost (F u)) μ ∧
    ∃ d : Law (C → Fin n), m.represents d ∧ d.E m.cost = ∫ u, m.cost (F u) ∂μ := by
  have hF (f) : MeasurableSet {u | F u = f} := by
    have h : {u | F u = f} = ⋂ c, {u | F u c = f c} := by ext; simp [funext_iff]
    rw [h]
    exact MeasurableSet.iInter fun c => hm c (f c)
  obtain ⟨hi, h⟩ := integral_fibres μ F hF m.cost
  refine ⟨hi, fibres μ F hF, ?_, h.symm⟩
  intro c
  ext x
  exact (event_fibres μ F hF (fun f => f c = x) (hm c x)).trans (hp c x)

theorem Hstar_le_integral {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (F : U → C → Fin n) (hm : ∀ c x, MeasurableSet {u | F u c = x})
    (hp : ∀ c x, μ.real {u | F u c = x} = (m.row c).mass x) :
    m.Hstar ≤ ∫ u, m.cost (F u) ∂μ := by
  obtain ⟨_, _, hd, he⟩ := m.compress_seed μ F hm hp
  exact (m.Hstar_le hd).trans he.le

/-- Conversely, an optimal law gives an independent probability-space seed on the
finite assignment space, with each sampled assignment used as it stands. -/
theorem optimal_measure :
    ∃ μ : Measure (C → Fin n), IsProbabilityMeasure μ ∧
      (∀ c x, MeasurableSet {f : C → Fin n | f c = x}) ∧
      (∀ c x, μ.real {f | f c = x} = (m.row c).mass x) ∧
      Integrable m.cost μ ∧ (∫ f, m.cost f ∂μ) = m.Hstar := by
  obtain ⟨d,hd,he⟩ := m.Hstar_attained
  let μ := atomic d
  have hF (a : C → Fin n) : MeasurableSet {f | id f = a} := measurableSet_singleton _
  have hm (c : C) (x : Fin n) : MeasurableSet {f : C → Fin n | f c = x} :=
    (measurable_pi_apply (X := fun _ : C => Fin n) c) (measurableSet_singleton x)
  have heq : fibres μ id hF = d := by
    ext a
    exact atomic_mass d a
  refine ⟨μ,inferInstance,hm,?_,(integral_fibres μ id hF m.cost).1,?_⟩
  · intro c x
    have h := event_fibres μ id hF (fun f => f c = x) (hm c x)
    rw [heq] at h
    exact h.symm.trans (congrArg (fun p : Law (Fin n) => p.mass x) (hd c))
  · exact (integral_fibres μ id hF m.cost).2.trans
      ((congrArg (fun e => e.E m.cost) heq).trans he)

end Model
end RankRead
