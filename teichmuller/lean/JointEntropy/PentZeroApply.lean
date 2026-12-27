import JointEntropy.PentZeroSound

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

def Certified (m : Band) (B : Box) := ∃ tree, verify m B tree = true ∧ safe tree = true
theorem Certified.left {m : Band} {B : Box} (i : ℕ) (h₁ : Certified m {B with h := i})
    (h₂ : Certified m {B with l := i}) : Certified m B := by
  obtain ⟨a,h₃,h₄⟩ := h₁; obtain ⟨b,h₅,h₆⟩ := h₂
  exact ⟨.left i a b,by simp [verify,h₃,h₅],by simp [safe,h₄,h₆]⟩
theorem Certified.up {m : Band} {B : Box} (i : ℕ) (hi : i ≤ 10^12) (h₁ : Certified m {B with b := i})
    (h₂ : Certified m {B with a := i}) : Certified m B := by
  obtain ⟨a,h₃,h₄⟩ := h₁; obtain ⟨b,h₅,h₆⟩ := h₂
  exact ⟨.up i a b,by simp [verify,h₃,h₅],by simp [safe,h₄,h₆];exact hi⟩
theorem apply_cert {m : Band} {B : Box} (hc : Certified m B) (hp : p ∈ Ioc (1:ℝ) 9.411)
    (hl : 0 < L) (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t)
    (hT : val m.tau ∈ Ioc (0:ℝ) 1) (hy : insideBox B L v) (hb : val B.b ≤ 1) : Goal m p L t v := by
  obtain ⟨tr,htr,hs⟩ := hc
  obtain ⟨Y,d,x,n,g,j,h₁,h₂,h₃⟩ := find_cell htr hs hy hb
  exact checked_goal hp hl ht hv hT h₁ h₂ h₃

theorem fee_lower {s f : ℝ} (hs : 0 < s) (hL : 0 < L) (he : tau L = s)
    (h : f ≤ 2.4*s*log (1/s)) : √(f*L) ≤ 2*√(credit L) := by
  rw [credit,he,show L/(s*L) = 1/s by field_simp,← sqrt_sq (by norm_num : (0:ℝ) ≤ 2),
    ← sqrt_mul (sq_nonneg _)]
  exact sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right h hL.le])

open JointEntropy.Cert
theorem log_lb {i j : ℕ} (hi : 0 < val i)
    (hc : ((pt j).exp * pt i).le (q 1000) = true) : val j ≤ log (1/val i) := by
  exact (le_log_iff_exp_le (by positivity)).mpr ((le_div_iff₀ hi).mpr (((point j).exp.mul (point i)).le c1000 hc))

end JointEntropy.Grid.PentProjection.Zero
