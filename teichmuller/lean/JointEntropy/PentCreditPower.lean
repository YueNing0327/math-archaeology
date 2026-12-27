import JointEntropy.PentCreditRows

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Cert
def D : ℕ := 10^12
def val (n : ℕ) : ℝ := n / (D:ℝ)
def pt (n : ℕ) : I := ⟨n*10^30,n*10^30,true⟩
theorem pt_ok (n : ℕ) : (pt n).Holds (val n) := by
  intro _; simp only [pt,val,v,D,S]; push_cast
  constructor <;> apply le_of_eq <;> ring
def up (z : I) : ℕ := (z.hi.toNat + (10^30 - 1)) / 10^30
def powTest (z : I) (y : ℕ) : Bool := z.ok && decide (up z ^ 143 ≤ y^128 * D^15)
theorem val_nn (n : ℕ) : 0 ≤ val n := by unfold val; positivity
theorem val_one {n : ℕ} (hn : n ≤ D) : val n ≤ 1 := by
  exact (div_le_one (by norm_num [D] : (0:ℝ) < D)).mpr (by exact_mod_cast hn)
theorem val_sub {n : ℕ} (hn : n ≤ D) : val (D-n) = 1-val n := by
  unfold val; rw [Nat.cast_sub hn,sub_div,div_self (by norm_num [D] : (D:ℝ) ≠ 0)]
theorem powTest_sound {z : I} {x : ℝ} {y : ℕ} (hz : z.Holds x) (hx : 0 ≤ x)
    (hy : y ≤ D) (ht : powTest z y = true) {γ : ℝ} (hg : γ ∈ Icc (0.873:ℝ) 0.894) :
    x^(1/γ) ≤ val y := by
  simp only [powTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hu : x ≤ val (up z) := by
    have he : z.hi ≤ (pt (up z)).lo := by simp only [pt,up]; omega
    exact (hz ht.1).2.trans ((v_mono he).trans ((pt_ok _) rfl).1)
  have hp : x^143 ≤ val y ^ 128 := by
    refine (pow_le_pow_left₀ hx hu 143).trans ?_
    have hi : (up z:ℝ)^143 ≤ (y:ℝ)^128 * (D:ℝ)^15 := by exact_mod_cast ht.2
    unfold val; rw [div_pow,div_pow,div_le_div_iff₀ (by norm_num [D]) (by norm_num [D])]
    exact (mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ (D:ℝ)^128)).trans_eq (by ring)
  have ho : x ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (show (143:ℕ) ≠ 0 by decide) (show (0:ℝ) ≤ 1 by norm_num)
    rw [one_pow]; exact hp.trans (pow_le_one₀ (val_nn _) (val_one hy))
  have he : (143/128:ℝ) ≤ 1/γ := (le_div_iff₀ (by linarith only [hg.1])).mpr (by linarith only [hg.2])
  refine (Real.rpow_le_rpow_of_exponent_ge' hx ho (by norm_num) he).trans ?_
  apply le_of_pow_le_pow_left₀ (show (128:ℕ) ≠ 0 by decide) (val_nn y)
  rw [← Real.rpow_mul_natCast hx,show (143/128:ℝ)*(128:ℕ) = (143:ℕ) by norm_num,Real.rpow_natCast]
  exact hp

theorem power_gain {γ X τ f j A m : ℝ} {y : ℕ} (r : Rate γ X τ)
    (hf : 0 ≤ f) (hj : 0 ≤ j) (hm : M f j ≤ m) (h1 : m ≤ 1) (hy : y ≤ D)
    (hleft : ((1+m)/2)^(1/γ) ≤ val y)
    (hright : (max 0 ((A-τ*j)/(2*X)))^(1/γ) ≤ val (D-y)) : Good γ X τ f j A := by
  have hm0 := M_nn hf j
  have ha := (Real.rpow_le_rpow (by linarith only [hm0] : (0:ℝ) ≤ (1+M f j)/2)
    (show (1+M f j)/2 ≤ (1+m)/2 by linarith only [hm]) (one_div_nonneg.mpr r.exp.1.le)).trans hleft
  rw [val_sub hy] at hright
  have he := hright.trans (sub_le_sub_left ha 1)
  have hu := Real.rpow_le_rpow (Real.rpow_nonneg (le_max_left _ _) _) he r.exp.1.le
  rw [← Real.rpow_mul (le_max_left _ _),one_div_mul_cancel r.exp.1.ne',Real.rpow_one] at hu
  have hi := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) r.pos)).mp ((le_max_right _ _).trans hu)
  exact ⟨hf,hj,hm.trans h1,by unfold dualGain; linarith only [hi]⟩
end JointEntropy.PentCredit
