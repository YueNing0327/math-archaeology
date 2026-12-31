/-
SPDX-License-Identifier: Apache-2.0
Permutation symmetry and averaging over the label clock. The bound for
arbitrary marginals also covers unused labels with zero probability.
-/
import ParametricDual

open MeasureTheory Filter Finset RankRead RankRead.Law
noncomputable section
namespace DualClock

variable {n : ℕ} [NeZero n]

def uniformLaw (n : ℕ) [NeZero n] := flat (Fin n)

theorem uniform_pos (i : Fin n) : 0 < (uniformLaw n).mass i := by
  change 0 < 1 / (Fintype.card (Fin n) : ℝ)
  positivity

theorem uniform_entropy (n : ℕ) [NeZero n] : (uniformLaw n).H = Real.log n := by
  rw [uniformLaw,H_flat,Fintype.card_fin]

theorem clock_permute (e : Equiv.Perm (Fin n)) (s : ℝ) (ω : Sample n) (i : Fin n) :
    let ω' := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e ω
    (sigma (logits 0 s ω')).mass (e i) = (sigma (logits 0 s ω)).mass i := by
  let ω' := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e ω
  have hf (j) : logits 0 s ω' (e j) = logits 0 s ω j := by
    simp only [logits,G,ω',MeasurableEquiv.piCongrLeft_apply_apply,Pi.zero_apply]
  have he : psi (logits 0 s ω') = psi (logits 0 s ω) := by
    unfold psi
    rw [← Equiv.sum_comp e (fun j => Real.exp (logits 0 s ω' j))]
    simp only [hf]
  change Real.exp (logits 0 s ω' (e i) - psi (logits 0 s ω')) = _
  rw [hf,he]
  rfl

theorem uniform_mean (s : ℝ) (i : Fin n) :
    (∫ ω, (sigma (logits 0 s ω)).mass i ∂clock n) = (uniformLaw n).mass i := by
  let f := fun j (ω : Sample n) => (sigma (logits 0 s ω)).mass j
  have hi (j) (_ : j ∈ univ) : Integrable (f j) (clock n) := sigma_integrable _ _ _
  have ht : ∑ j, (∫ ω, f j ω ∂clock n) = 1 := by
    rw [← integral_finsetSum _ hi]
    simp only [f,total,integral_const,probReal_univ,one_smul]
  let p : Law (Fin n) := ⟨fun j => ∫ ω, f j ω ∂clock n,
    fun j => integral_nonneg (fun _ => (sigma _).nonneg j),ht⟩
  have he : p = flat (Fin n) := by
    apply flat_of_equal
    intro j k
    let e := Equiv.swap j k
    have hm := measurePreserving_piCongrLeft (fun _ => raw) e
    have h := hm.integral_comp' (f k)
    have hg (ω) : f k (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e ω) = f j ω := by
      simpa only [e,Equiv.swap_apply_left] using clock_permute e s ω j
    simp only [hg] at h
    exact h
  exact congrArg (fun q : Law (Fin n) => q.mass i) he

theorem mean_kernel (s : ℝ) (a : Fin n → ℝ) :
    Integrable (fun ω => (sigma (logits 0 s ω)).E a) (clock n) ∧
    (∫ ω, (sigma (logits 0 s ω)).E a ∂clock n) = (uniformLaw n).E a := by
  have hi (i) (_ : i ∈ univ) :
      Integrable (fun ω => (sigma (logits 0 s ω)).mass i * a i) (clock n) :=
    (sigma_integrable _ _ _).mul_const _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold E
  rw [integral_finsetSum _ hi]
  simp only [integral_mul_const, uniform_mean]

theorem exp_ratio (z : Fin n → ℝ) (s : ℝ) (ω : Sample n) :
    Real.exp (psi (logits z s ω) - psi (logits 0 s ω)) =
      (sigma (logits 0 s ω)).E (fun i => Real.exp (z i)) := by
  have h : 0 < ∑ i, Real.exp (logits z s ω i) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [Real.exp_sub,show Real.exp (psi (logits z s ω)) = _ from Real.exp_log h,
    div_eq_mul_inv,sum_mul,E]
  refine sum_congr rfl fun i _ => ?_
  change _ = Real.exp (_ - _) * _
  rw [← Real.exp_neg,← Real.exp_add,← Real.exp_add]
  congr 1
  simp only [logits,Pi.zero_apply]
  ring

theorem ceiling_spread (z : Fin n → ℝ) (s : ℝ) :
    (uniformLaw n).E z ≤ ceiling z s - ceiling (0 : Fin n → ℝ) s ∧
    ceiling z s - ceiling (0 : Fin n → ℝ) s ≤ (uniformLaw n).E (fun i => Real.exp (z i)) - 1 := by
  have h := (psi_integrable z s).sub (psi_integrable 0 s)
  have hi : Integrable (fun ω => psi (logits z s ω) - psi (logits 0 s ω)) (clock n) := h
  rw [ceiling,ceiling,← integral_sub (psi_integrable _ _) (psi_integrable _ _)]
  constructor
  · rw [← (mean_kernel s z).2]
    refine integral_mono (mean_kernel s z).1 hi fun ω => ?_
    have he := reward_le z s (sigma (logits 0 s ω)) ω
    have ho := reward_sigma (0 : Fin n → ℝ) s ω
    have hz : (sigma (logits 0 s ω)).E 0 = 0 := by simp [E]
    unfold reward at he ho
    dsimp only
    linarith only [he,ho,hz]
  · let a := fun i => Real.exp (z i)
    have hu : (uniformLaw n).E a - 1 =
        ∫ ω, (sigma (logits 0 s ω)).E a - 1 ∂clock n := by
      rw [integral_sub (mean_kernel _ _).1 (integrable_const _),integral_const,
        probReal_univ,one_smul,(mean_kernel _ _).2]
    rw [hu]
    refine integral_mono hi ((mean_kernel s a).1.sub (integrable_const _)) fun ω => ?_
    have he := Real.add_one_le_exp (psi (logits z s ω) - psi (logits 0 s ω))
    rw [exp_ratio] at he
    exact le_sub_iff_add_le.mpr he

def Λ (n : ℕ) [NeZero n] (s : ℝ) := ceiling (0 : Fin n → ℝ) s - Real.log n

theorem Fp_uniform (n : ℕ) [NeZero n] (s : ℝ) : Fp (uniformLaw n) s = Λ n s := by
  apply le_antisymm
  · refine (Fp_le _ s 0).trans ?_
    rw [centered,uniform_entropy,Λ,show (uniformLaw n).E 0 = 0 by simp [E],sub_zero]
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨z,rfl⟩
    rw [centered,uniform_entropy,Λ]
    linarith only [(ceiling_spread z s).1]

theorem Λ_zero (n : ℕ) [NeZero n] : Λ n 0 = 0 := by
  rw [Λ,ceiling_zero]
  simp [psi]

/-- The comparison with the uniform alphabet without assuming p has full support. -/
theorem Fp_le_uniform (p : Law (Fin n)) (s : ℝ) : Fp p s ≤ Λ n s := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let z := fun i => Real.log (n * p.mass i + δ)
  have hz (i) : 0 < n * p.mass i + δ := add_pos_of_nonneg_of_pos
    (mul_nonneg hn.le (p.nonneg _)) hδ
  have hu : (uniformLaw n).E (fun i => Real.exp (z i)) = 1 + δ := by
    simp only [E,z,Real.exp_log (hz _),uniformLaw,flat,Fintype.card_fin,← mul_sum,
      sum_add_distrib,p.total,mul_one,sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have hp : Real.log n - p.H ≤ p.E z := by
    have he : Real.log n - p.H = p.E (fun i => Real.log n + Real.log (p.mass i)) := by
      rw [E_add,E_const,H,sub_neg_eq_add]
    rw [he]
    refine p.E_mono fun i hi => ?_
    rw [← Real.log_mul hn.ne' hi.ne']
    exact Real.log_le_log (mul_pos hn hi) (le_add_of_nonneg_right hδ.le)
  have he := (ceiling_spread z s).2
  rw [hu] at he
  refine (Fp_le _ s z).trans ?_
  rw [centered,Λ]
  linarith only [he,hp]

end DualClock
