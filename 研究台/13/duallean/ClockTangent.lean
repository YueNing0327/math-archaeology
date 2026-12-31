/-
SPDX-License-Identifier: Apache-2.0
All directional first derivatives of the averaged log-partition function.
The uniform integrable bound uses only the first absolute clock moment.
-/
import ExactFrontier
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Order.MonotoneContinuity
open MeasureTheory Filter
open Finset RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace DualClock
variable {n : ℕ} [NeZero n]

theorem psi_derivative (z a : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun u => psi (fun i => z i + u*a i))
      ((sigma (fun i => z i + t*a i)).E a) t := by
  have hn : 0 < ∑ i, Real.exp (z i + t*a i) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have he (i) (_ : i ∈ univ) : HasDerivAt (fun u => Real.exp (z i + u*a i))
      (Real.exp (z i + t*a i) * a i) t := by
    simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (a i)).const_add (z i)).exp
  refine ((HasDerivAt.fun_sum he).log hn.ne').congr_deriv ?_
  simp only [E,sigma,Real.exp_sub,psi,Real.exp_log hn,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun i _ => by ring

def lineZ (z a : Fin n → ℝ) (u : ℝ) (i : Fin n) := z i + u*a i

def lineD (z a : Fin n → ℝ) (s v u : ℝ) (ω : Sample n) :=
  (sigma (logits (lineZ z a u) (s+u*v) ω)).E (logits a v ω)

theorem path_derivative (z a : Fin n → ℝ) (s v u : ℝ) (ω : Sample n) :
    HasDerivAt (fun t => psi (logits (lineZ z a t) (s+t*v) ω))
      (lineD z a s v u ω) u := by
  have he (t) : logits (lineZ z a t) (s+t*v) ω =
      fun i => logits z s ω i + t * logits a v ω i := by
    funext i
    unfold lineZ logits
    ring
  unfold lineD
  simp_rw [he]
  exact psi_derivative _ _ _

theorem lineD_continuous (z a : Fin n → ℝ) (s v u : ℝ) :
    Continuous (lineD z a s v u) := by
  let c := logits (lineZ z a u) (s+u*v)
  exact continuous_finsetSum (f := fun i ω => (sigma (c ω)).mass i * logits a v ω i)
    univ fun i _ => ((sigma_continuous i).comp (logits_continuous _ _)).mul
      ((continuous_apply i).comp (logits_continuous _ _))

theorem tangent (z a : Fin n → ℝ) (s v : ℝ) :
    HasDerivAt (fun u => ceiling (lineZ z a u) (s+u*v))
      (∫ ω, (sigma (logits z s ω)).E (logits a v ω) ∂clock n) 0 := by
  let B := fun ω => ∑ i, |logits a v ω i|
  have hi : Integrable B (clock n) := integrable_finsetSum _ (fun i _ =>
    ((integrable_const (a i)).add ((G_int i).const_mul v)).abs)
  have hg := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t ω => psi (logits (lineZ z a t) (s+t*v) ω))
    (F' := lineD z a s v) (x₀ := 0) (s := Set.univ) (μ := clock n) (bound := B)
    Filter.univ_mem (Eventually.of_forall fun _ => (psi_integrable _ _).aestronglyMeasurable)
    (psi_integrable _ _) (lineD_continuous _ _ _ _ _).aestronglyMeasurable
    (Eventually.of_forall fun ω t _ => by
      rw [Real.norm_eq_abs]; exact abs_mean _ _)
    hi (Eventually.of_forall fun ω t _ => path_derivative _ _ _ _ _ ω)
  have h0 : lineZ z a 0 = z := by funext i; simp [lineZ]
  simpa only [ceiling,lineD,h0,zero_mul,add_zero] using hg.2

omit [NeZero n] in
theorem logits_zero (z : Fin n → ℝ) (ω : Sample n) : logits z 0 ω = z := by
  funext i
  simp [logits]

omit [NeZero n] in
theorem logits_one (ω : Sample n) : logits 0 1 ω = G ω := by
  funext i
  simp [logits]

theorem stationary_origin (z : Fin n → ℝ) : HasDerivAt (ceiling z) 0 0 := by
  have hl : ∀ u, lineZ z 0 u = z := fun u => by funext i; simp [lineZ]
  have he : (∫ ω, (sigma z).E (G ω) ∂clock n) = 0 := by
    unfold E
    rw [integral_finsetSum _ (fun i _ => (G_int i).const_mul ((sigma z).mass i))]
    simp only [integral_const_mul,G_zero,mul_zero,sum_const_zero]
  simpa only [hl,mul_one,zero_add,logits_zero,logits_one,he]
    using tangent z 0 0 1

omit [NeZero n] in
theorem ceiling_zero (z : Fin n → ℝ) : ceiling z 0 = psi z := by
  simp only [ceiling,logits_zero,integral_const,probReal_univ,one_smul]

/-- A supporting slope recovers both balance equations, without assuming that
the minimizing intercept depends smoothly on s. -/
theorem balance {p : Law (Fin n)} {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ p.H)
    {z : Fin n → ℝ} {s : ℝ} (he : ceiling z s - p.E z - s*d = frontier p d)
    (a : Fin n → ℝ) (v : ℝ) :
    (∫ ω, (sigma (logits z s ω)).E (logits a v ω) ∂clock n) = p.E a + v*d := by
  let f := fun u => ceiling (lineZ z a u) (s+u*v) - p.E (lineZ z a u) - (s+u*v)*d
  have h₀ : f 0 = frontier p d := by
    have hz : lineZ z a 0 = z := by funext i; simp [lineZ]
    simpa only [f,hz,zero_mul,add_zero] using he
  have hm : IsLocalMin f 0 := Eventually.of_forall fun u =>
    h₀.le.trans (frontier_le p hd hu _ _)
  have hl : HasDerivAt (fun u => p.E (lineZ z a u)) (p.E a) 0 := by
    have hr (u) : p.E (lineZ z a u) = p.E z + u*p.E a := by
      unfold lineZ
      rw [E_add,E_mul]
    simp_rw [hr]
    simpa only [one_mul] using ((hasDerivAt_id' (0:ℝ)).mul_const (p.E a)).const_add (p.E z)
  have ha := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add s
  have h := hm.hasDerivAt_eq_zero (((tangent z a s v).fun_sub hl).fun_sub (ha.mul_const d))
  linarith only [h]

end DualClock
