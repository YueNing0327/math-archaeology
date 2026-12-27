import JointEntropy.RefinedDefs
import JointEntropy.HexOriginalData

/-! Row-law envelope for the second-layer entropy and variance prices. -/
noncomputable section
namespace JointEntropy.Hex
open Set

def reward (a m u : ℝ) := a*H u + m*(u*(1-u))

def roof (a m k u : ℝ) := min (3*u) (min (2*reward a m u) (k*(1-u)))

structure ValidRoof (a m k : ℝ) : Prop where
  ha : 0 ≤ a
  hm : 0 ≤ m
  hsum : 0.508 ≤ a+m
  hk : k ∈ Icc 0 1
  hcap : k/2 ≤ 0.90*(a+m)

structure Domination (K : ℝ → ℝ) (a m : ℝ) : Prop where
  conc : ConcaveOn ℝ (Icc 0 1) K
  zero : K 0 = 0
  one : K 1 = 0
  right : ∀ q ∈ Icc (0:ℝ) 1, K q ≤ 1-q
  left : ∀ q ∈ Icc (0:ℝ) 1, K q ≤ 7*q
  small : ∀ q ∈ Icc (0:ℝ) 0.08, ∀ t ∈ Icc (0:ℝ) q,
    K t/2 + 0.116*(q-t) ≤ reward a m q
  large : ∀ q ∈ Icc (0.90:ℝ) 1, ∀ t ∈ Icc (0:ℝ) (1-q),
    K (1-t)/2 + 0.116*K (1-q-t) ≤ reward a m q
  middle : ∀ q ∈ Icc (0.08:ℝ) 0.90,
    K q/2 ≤ reward a m q ∧ 0.116*K (1-q) ≤ reward a m q ∧
    ∀ x ∈ Icc (0:ℝ) 1, 0.095*K x ≤ reward a m q

end JointEntropy.Hex
