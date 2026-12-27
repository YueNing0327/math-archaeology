import JointEntropy.StableDefs

/-! Linearity of the stable-mixture limit. Only the positive sample sizes
require integrability, so the identities for sums hold eventually. -/

open Filter MeasureTheory
open scoped Topology
namespace Teichmuller.Mix

def Averages {n : ℕ} (a : Table n) (p q : ℝ) (F : Table n → ℝ → ℝ) : Prop :=
  (∀ N : ℕ, 0 < N →
    Integrable (fun ω : Draw n N => F (drawTable p q a ω) q) (law (p/q) n N)) ∧
  Tendsto (fun N : ℕ => ∫ ω : Draw n N, F (drawTable p q a ω) q ∂law (p/q) n N)
    atTop (𝓝 (costFactor (1/q) (p/q) * F a p))

variable {n : ℕ} {a : Table n} {p q : ℝ} {F G : Table n → ℝ → ℝ}

theorem Averages.add (hF : Averages a p q F) (hG : Averages a p q G) :
    Averages a p q (fun b t => F b t + G b t) := by
  refine ⟨fun N hN => (hF.1 N hN).add (hG.1 N hN), ?_⟩
  rw [mul_add]
  refine (hF.2.add hG.2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (integral_add (hF.1 N hN) (hG.1 N hN)).symm

theorem Averages.sub (hF : Averages a p q F) (hG : Averages a p q G) :
    Averages a p q (fun b t => F b t - G b t) := by
  refine ⟨fun N hN => (hF.1 N hN).sub (hG.1 N hN), ?_⟩
  rw [mul_sub]
  refine (hF.2.sub hG.2).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (integral_sub (hF.1 N hN) (hG.1 N hN)).symm

theorem Averages.mul_const (hF : Averages a p q F) (c : ℝ) :
    Averages a p q (fun b t => F b t * c) := by
  refine ⟨fun N hN => (hF.1 N hN).mul_const c, ?_⟩
  rw [← mul_assoc]
  refine (hF.2.mul_const c).congr' ?_
  filter_upwards with N
  exact (integral_mul_const _ _).symm

theorem Averages.sum {ι : Type*} [Fintype ι] {F : ι → Table n → ℝ → ℝ}
    (hF : ∀ i, Averages a p q (F i)) :
    Averages a p q (fun b t => ∑ i, F i b t) := by
  refine ⟨fun N hN => integrable_finsetSum Finset.univ (fun i _ => (hF i).1 N hN), ?_⟩
  rw [Finset.mul_sum]
  refine (tendsto_finsetSum Finset.univ (fun i _ => (hF i).2)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (integral_finsetSum Finset.univ (fun i _ => (hF i).1 N hN)).symm

end Teichmuller.Mix
