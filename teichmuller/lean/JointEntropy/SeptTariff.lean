import JointEntropy.NarrowMerge
import JointEntropy.SevenTail
import JointEntropy.NineFinish

noncomputable section
open Set
namespace JointEntropy.Sept

def T (q : ℝ) := sevenThreshold q
def C (a : ℝ) := 5*((1+a)*Real.log (1+a)-a)
def E (a : ℝ) := 3.32*a^2/2
def B (q : ℝ) := negativePrice q (T q) 3.32
def rate (q : ℝ) := negativeSlope q (T q) 3.32
def admissible (q : ℝ) := q ∈ Icc (0.774:ℝ) 0.776
abbrev grad := Ten.grad
def root (v : ℝ) := (2/v)^(1/(5:ℝ))
def Contact (p v : ℝ) := v ∈ Icc (0.1136:ℝ) 0.1137 ∧ grad p v = root v
def time (v : ℝ) := -Real.log v + min (Real.log 2) ((1/6)*(1-v)/v)
def governs (q p : ℝ) := admissible q ∧ ∀ v ∈ Ioc (0:ℝ) 1,
  heightFactor p v ≤ time v + B q (time v)

variable {q : ℝ}

theorem T_bounds (hq : admissible q) : T q ∈ Icc (0.2844:ℝ) 0.2845 :=
  Ioo_subset_Icc_self (sevenThreshold_bounds hq)

theorem B_affine (_hq : admissible q) {a : ℝ} (ha : a ∈ Icc (0:ℝ) q) (t : ℝ) :
    a*(t-T q)-E a ≤ B q t := by
  unfold B E
  exact negativePrice_affine_le (by norm_num : (0:ℝ) < 3.32) ha (T q) t

def tariff (hq : admissible q) : Low.Tariff where
  F := 1.776
  B := B q
  slope := rate q
  lower := by norm_num
  upper := by norm_num
  cont := negativeSlope_continuous _ _ _
  diff := negativePrice_hasDerivAt (by linarith only [hq.1]) (by norm_num) (T q)
  zero := fun ht => negativePrice_of_nonpos (by linarith only [hq.1])
    (by norm_num) (by linarith only [(T_bounds hq).1]) ht
  flat := by
    intro t ht
    rw [rate, negativeSlope, max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith only [ht,(T_bounds hq).1]) (by norm_num)),
      min_eq_right (by linarith only [hq.1])]
  mono := negativeSlope_mono (by norm_num) q (T q)
  bound := fun t => by
    rw [show (1.776:ℝ)-1 = 0.776 by norm_num]
    exact Icc_subset_Icc le_rfl hq.2
      (negativeSlope_mem (by linarith only [hq.1]) (T q) 3.32 t)
  exp := by
    rw [show (1.776:ℝ)-1 = 0.776 by norm_num]
    exact negativePrice_seven_le hq (by linarith only [(T_bounds hq).1])

end JointEntropy.Sept
