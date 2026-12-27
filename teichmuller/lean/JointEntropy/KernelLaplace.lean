import JointEntropy.KernelTensor
import JointEntropy.GridLoss
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! The discount is a positive Gamma mixture of antitone tensors. Only
finite sums need to cross the one-dimensional integral. -/

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid

variable {d m : ℕ} {E : Set (Cell d m)}

section Mixture

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} {f : T → Cell d m → ℝ}

/-- A finite weighted sum commutes with integration, including an empty
line box, when the individual weights are integrable. -/
private theorem weight_mix (hf : ∀ x, Integrable (fun t => f t x) μ) (A : Set (Cell d m)) :
    Integrable (fun t => weightSum (f t) A) μ ∧
      (∫ t, weightSum (f t) A ∂μ) = weightSum (fun x => ∫ t, f t x ∂μ) A := by
  have hi (x : Cell d m) (_ : x ∈ Finset.univ) :
      Integrable (fun t => A.indicator (f t) x) μ := by
    by_cases hx : x ∈ A
    · simpa only [indicator_of_mem hx] using hf x
    · simp only [indicator_of_notMem hx]
      exact integrable_zero _ _ _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold weightSum
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A
  · simp only [indicator_of_mem hx]
  · simp [indicator_of_notMem hx]

/-- Comparison is preserved by integrable mixtures. -/
theorem BoxComparison.integral (hf : ∀ x, Integrable (fun t => f t x) μ)
    (h : ∀ᵐ t ∂μ, BoxComparison E (f t)) :
    BoxComparison E (fun x => ∫ t, f t x ∂μ) := by
  have hi (x : Cell d m) : Integrable (fun t => boxMean E (f t) x) μ :=
    (weight_mix hf (lineBox E x)).1.const_mul _
  have heq : (fun x => ∫ t, boxMean E (f t) x ∂μ) =
      boxMean E (fun x => ∫ t, f t x ∂μ) := by
    funext x
    unfold boxMean
    rw [integral_const_mul, (weight_mix hf _).2]
  have hmono := integral_mono_ae (weight_mix hf E).1 (weight_mix hi E).1 h
  rw [(weight_mix hf E).2, (weight_mix hi E).2, heq] at hmono
  exact hmono

end Mixture

private def laplace (p z t : ℝ) :=
  t^(gamma p - 1) * Real.exp (-((1+z)*t)) / Real.Gamma (gamma p)

/-- The rate is 1+z, so this is the unscaled discount (no extra power
of the Gamma parameter). Nonvanishing of the exact integral also certifies
integrability, since an undefined Bochner integral would be zero. -/
private theorem laplace_disc {p z : ℝ} (hp : 1 < p) (hz : 0 ≤ z) :
    Integrable (laplace p z) (volume.restrict (Ioi 0)) ∧
    (∫ t in Ioi 0, laplace p z t) = disc p z := by
  have hγ : 0 < gamma p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  have hr : 0 < 1+z := by positivity
  have heq : (∫ t in Ioi 0, laplace p z t) = disc p z := by
    unfold laplace disc
    rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hγ hr,
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hγ).ne', one_div,
      Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  refine ⟨?_, heq⟩
  by_contra h
  exact (Real.rpow_pos_of_pos hr (-gamma p)).ne' (heq.symm.trans (integral_undef h))

private def laplaceWeight (m : ℕ) (p : ℝ) (c u : Pt d) (t : ℝ) (j : Fin d) (i : Fin m) :=
  Real.exp (-(c j * |((i.val:ℝ)+u j)/m|^p * t))

private theorem laplace_antitone [NeZero m] {p t : ℝ} {c u : Pt d}
    (hp : 1 < p) (hc : 0 ≤ c) (hu : u ∈ unit d) (ht : 0 ≤ t) (j : Fin d) :
    Antitone (laplaceWeight m p c u t j) := by
  intro i i' hii
  have hval : (i.val:ℝ) ≤ i'.val := by exact_mod_cast (Fin.le_def.mp hii)
  have hu' : 0 < u j := ((mem_univ_pi.mp hu) j).1
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hi : 0 ≤ ((i.val:ℝ)+u j)/m := by positivity
  have hi' : 0 ≤ ((i'.val:ℝ)+u j)/m := by positivity
  unfold laplaceWeight
  rw [Real.exp_le_exp, neg_le_neg_iff, abs_of_nonneg hi, abs_of_nonneg hi']
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hc j)) ht
  exact Real.rpow_le_rpow hi (div_le_div_of_nonneg_right (add_le_add_left hval _) hm.le)
    (zero_le_one.trans hp.le)

private theorem laplace_tensor (p : ℝ) (c u : Pt d) (t : ℝ) :
    (fun x : Cell d m => laplace p (powerSum p c (point x u)) t) =
      fun x => (t^(gamma p - 1) * Real.exp (-t) / Real.Gamma (gamma p)) *
        monoTensor (laplaceWeight m p c u t) x := by
  funext x
  unfold laplace powerSum monoTensor laplaceWeight point
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_mul,
    add_mul, one_mul, neg_add, Real.exp_add]
  ring

theorem disc_comparison [NeZero m]
    (hb : ∀ w : Fin d → Fin m → ℝ, (∀ j, Antitone (w j)) → (∀ j i, 0 ≤ w j i) →
      BoxComparison E (monoTensor w)) {p : ℝ} {c : Pt d}
    (hp : 1 < p) (hc : 0 ≤ c) {u : Pt d} (hu : u ∈ unit d) :
    BoxComparison E (fun x => disc p (powerSum p c (point x u))) := by
  have hrep (x : Cell d m) := laplace_disc hp (powerSum_nonneg p hc (point x u))
  simp_rw [← fun x => (hrep x).2]
  refine BoxComparison.integral (f := fun t x => laplace p (powerSum p c (point x u)) t)
    (fun x => (hrep x).1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hγ : 0 < gamma p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  rw [laplace_tensor]
  exact (hb _ (laplace_antitone hp hc hu ht0)
    (fun _ _ => (Real.exp_pos _).le)).smul (by positivity)


/-- The initial-box version follows by the finite telescoping expansion. -/
theorem disc_comparison_of_prefixes [NeZero m]
    (hb : ∀ Q : Fin d → Set (Fin m), (∀ j, IsLowerSet (Q j)) →
      BoxComparison E (monoTensor (fun j => (Q j).indicator (fun _ => 1))))
    {p : ℝ} {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c) {u : Pt d} (hu : u ∈ unit d) :
    BoxComparison E (fun x => disc p (powerSum p c (point x u))) :=
  disc_comparison (comparison_of_prefixes hb) hp hc hu

end JointEntropy.Grid
