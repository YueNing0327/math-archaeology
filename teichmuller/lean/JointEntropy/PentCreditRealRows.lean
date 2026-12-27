import JointEntropy.PentCreditStrong

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
def RealRows (p : ℝ) : Prop :=
  ∀ {c : Pt 4} (i k : Fin 4), i ≠ k → 0 ≤ c → ∀ {h w u : ℝ}, 0 < h → 0 < w →
    c i = (1/h)^p → c k = (w/h)^p → 0 < qMean p c i → 0 < qMean p c k →
    u ∈ Icc (0:ℝ) 1 → u*qMean p c i ≤ qHat p c i →
    Envelope h w (h*qMean p c i) (h/w*qMean p c k) u (gamma p)
end JointEntropy.PentCredit
