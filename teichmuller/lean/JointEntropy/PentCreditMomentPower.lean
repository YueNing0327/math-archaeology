import JointEntropy.PentCreditAngle
import JointEntropy.PentCreditCheck

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
open JointEntropy.Cert
def below (n m a b : ℕ) : Bool := decide (a^m*D^n ≤ b^n*D^m)
def above (n m a b : ℕ) : Bool := decide (a^n*D^m ≤ b^m*D^n)
theorem below_ok {n m a b : ℕ} (hm : m ≠ 0) (ht : below n m a b = true) :
    val a ≤ val b ^ ((n:ℝ)/m) := by
  have hi : (a:ℝ)^m*(D:ℝ)^n ≤ (b:ℝ)^n*(D:ℝ)^m := by exact_mod_cast of_decide_eq_true ht
  apply le_of_pow_le_pow_left₀ hm (Real.rpow_nonneg (val_nn b) _)
  rw [←Real.rpow_mul_natCast (val_nn b),div_mul_cancel₀ _ (by exact_mod_cast hm : (m:ℝ) ≠ 0),Real.rpow_natCast]
  unfold val; rw [div_pow,div_pow,div_le_div_iff₀ (by norm_num [D]) (by norm_num [D])]
  exact hi
theorem above_ok {n m a b : ℕ} (hm : m ≠ 0) (ht : above n m a b = true) :
    val a ^ ((n:ℝ)/m) ≤ val b := by
  have hi : (a:ℝ)^n*(D:ℝ)^m ≤ (b:ℝ)^m*(D:ℝ)^n := by exact_mod_cast of_decide_eq_true ht
  apply le_of_pow_le_pow_left₀ hm (val_nn b)
  rw [←Real.rpow_mul_natCast (val_nn a),div_mul_cancel₀ _ (by exact_mod_cast hm : (m:ℝ) ≠ 0),Real.rpow_natCast]
  unfold val; rw [div_pow,div_pow,div_le_div_iff₀ (by norm_num [D]) (by norm_num [D])]
  exact hi
def lowCheck (a l : ℕ) := if l ≤ D then below 109 17 a l else below 141 22 a l
def highCheck (u b : ℕ) := if u ≤ D then above 141 22 u b else above 109 17 u b
theorem low_ok (r : Range p) {a l : ℕ} (ht : lowCheck a l = true) : val a ≤ val l ^ (p-3) := by
  have hlo : ((141:ℕ):ℝ)/(22:ℕ) ≤ p-3 := by norm_num; linarith only [r.lo]
  have hhi : p-3 ≤ ((109:ℕ):ℝ)/(17:ℕ) := by norm_num; linarith only [r.hi]
  unfold lowCheck at ht; split at ht
  · exact (below_ok (by decide : (17:ℕ) ≠ 0) ht).trans
      (Real.rpow_le_rpow_of_exponent_ge' (val_nn _) (val_one ‹_›) (by linarith only [r.lo]) hhi)
  · have h : 1 ≤ val l := (one_le_div (by norm_num [D] : (0:ℝ) < D)).mpr
      (by exact_mod_cast (lt_of_not_ge ‹¬l ≤ D›).le)
    exact (below_ok (by decide : (22:ℕ) ≠ 0) ht).trans (Real.rpow_le_rpow_of_exponent_le h hlo)
theorem high_ok (r : Range p) {u b : ℕ} (ht : highCheck u b = true) : val u ^ (p-3) ≤ val b := by
  have hlo : ((141:ℕ):ℝ)/(22:ℕ) ≤ p-3 := by norm_num; linarith only [r.lo]
  have hhi : p-3 ≤ ((109:ℕ):ℝ)/(17:ℕ) := by norm_num; linarith only [r.hi]
  unfold highCheck at ht; split at ht
  · exact (Real.rpow_le_rpow_of_exponent_ge' (val_nn _) (val_one ‹_›) (by positivity) hlo).trans
      (above_ok (by decide : (22:ℕ) ≠ 0) ht)
  · have h : 1 ≤ val u := (one_le_div (by norm_num [D] : (0:ℝ) < D)).mpr
      (by exact_mod_cast (lt_of_not_ge ‹¬u ≤ D›).le)
    exact (Real.rpow_le_rpow_of_exponent_le h hhi).trans (above_ok (by decide : (17:ℕ) ≠ 0) ht)
def enclosure (l u : ℕ) (ok : Bool) : I := ⟨(pt l).lo,(pt u).hi,ok⟩
theorem enc_ok {l u : ℕ} {ok : Bool} (h : ok = true → val l ≤ t ∧ t ≤ val u) :
    (enclosure l u ok).Holds t := fun ho => ⟨((pt_ok l) rfl).1.trans (h ho).1,
      (h ho).2.trans ((pt_ok u) rfl).2⟩
def down (z : I) := z.lo.toNat / 10^30
def gammaI (z : I) (a b : ℕ) := enclosure a b (z.ok && below 8 9 a (down z) && above 17 19 (up z) b)
theorem gammaI_ok (r : Range p) {z : I} (hz : z.Holds t) (ht : 1 ≤ t) (a b : ℕ) :
    (gammaI z a b).Holds (t^gamma p) := by
  apply enc_ok; intro he
  simp only [Bool.and_eq_true] at he
  obtain ⟨hl,hu⟩ := hz he.1.1
  have hd : val (down z) ≤ t := by
    rcases le_total z.lo 0 with hn|hn
    · have hzero : down z = 0 := by unfold down; omega
      rw [hzero,show val 0 = 0 by norm_num [val]]; linarith
    have hle : (pt (down z)).hi ≤ z.lo := by simp only [pt,down]; omega
    exact ((pt_ok _) rfl).2.trans ((v_mono hle).trans hl)
  have hu1 : t ≤ val (up z) := by
    have hle : z.hi ≤ (pt (up z)).lo := by simp only [pt,up]; omega
    exact hu.trans ((v_mono hle).trans ((pt_ok _) rfl).1)
  refine ⟨(below_ok (by decide : (9:ℕ) ≠ 0) he.1.2).trans ?_,le_trans ?_ (above_ok (by decide : (19:ℕ) ≠ 0) he.2)⟩
  · exact (Real.rpow_le_rpow (val_nn _) hd (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le ht (by norm_num; linarith only [r.g.1]))
  · exact (Real.rpow_le_rpow_of_exponent_le ht (show gamma p ≤ ((17:ℕ):ℝ)/(19:ℕ) by norm_num; linarith only [r.g.2])).trans
      (Real.rpow_le_rpow (zero_le_one.trans ht) hu1 (by positivity))
end JointEntropy.PentCredit
