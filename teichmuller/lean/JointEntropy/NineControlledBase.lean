import JointEntropy.PairDefs

/-! A common comparison of marginal losses for the paired-height arguments.
The ratio α denotes κ/λ. All constants, including the cap M, are parameters;
only the final scalar inequality at the cap depends on the dimension. -/

noncomputable section
open Real Set
namespace JointEntropy.Pairing

variable {κ α t m M : ℝ}

/-- The lower bound for a retained slope at displacement t. -/
def retained (κ α t m : ℝ) := max 0 ((1-(1-κ*m)*exp (α*t))/κ)

theorem retained_le_self (hκ : 0 < κ) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hm : 0 ≤ m) (hcap : κ*m ≤ 1) :
    retained κ α t m ≤ m := by
  refine max_le hm ((div_le_iff₀ hκ).mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left (one_le_exp (mul_nonneg hα ht))
    (sub_nonneg.mpr hcap)]

/-- Taking the positive part does not increase the upper slope bound. -/
theorem retained_increment (hκ : 0 < κ) (hm : m ≤ M) (α t : ℝ) :
    retained κ α t M - retained κ α t m ≤ exp (α*t)*(M-m) := by
  have hn := mul_nonneg (exp_pos (α*t)).le (sub_nonneg.mpr hm)
  have he : (1-(1-κ*M)*exp (α*t))/κ =
      (1-(1-κ*m)*exp (α*t))/κ + exp (α*t)*(M-m) := by
    field_simp
    ring
  rw [retained, retained, he, sub_le_iff_le_add']
  exact max_le (add_nonneg (le_max_left _ _) hn) (add_le_add_left (le_max_right _ _) _)

/-- Even after the possible displacement of the old labels, the fraction
of retained rows bounds the growth factor for the old slope. -/
private theorem retained_factor {d z : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hα : 0 ≤ α) (hl : α*L d ≤ 1) :
    exp (-z) * exp (α*(z+slack d z)) ≤ 1 := by
  have h1 : 0 ≤ L d-1 := by unfold L; linarith only [hd]
  have hs : z+slack d z ≤ L d*z := by
    have ht : 1-exp (-z) ≤ z := by linarith only [add_one_le_exp (-z)]
    unfold slack
    linarith only [mul_le_mul_of_nonneg_left ht h1]
  rw [← exp_add, exp_le_one_iff]
  linarith only [mul_le_mul_of_nonneg_left hs hα, mul_le_mul_of_nonneg_right hl hz]

/-- Pointwise form of nine-marginal §1. This is purely scalar: x,y may
describe any two admissible nested backgrounds. -/
theorem pair_drop {P : Plan} {z x y a b n : ℝ}
    (h : Pair P.d z x y a b) (hκ : 0 < κ) (hα : 0 ≤ α)
    (hcap : κ*P.M ≤ 1) (hl : α*L P.d ≤ 1)
    (hm : m ∈ Icc 0 P.M) (hn : 0 ≤ n)
    (hmodel : (1-(1-κ*m)*exp (α*(b-a)))/κ ≤ n)
    (hdrop : L P.d*P.M - z - exp (-z)*(L P.d-slack P.d z) *
      retained κ α (z+slack P.d z) P.M ≤ P.μ) :
    x*m-exp (-z)*y*n ≤ z+P.μ := by
  let r := exp (-z)
  let J := slack P.d z
  let B := retained κ α (z+J)
  have hr : 0 ≤ r := (exp_pos _).le
  have hr1 : r ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr h.hz)
  have hL : 1 ≤ L P.d := by unfold L; linarith only [P.hd.1]
  have hJ : 0 ≤ J := mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hr1)
  have hJ' : 0 ≤ L P.d-J := sub_nonneg.mpr
    ((mul_le_of_le_one_right (sub_nonneg.mpr hL) (sub_le_self 1 hr)).trans
      (sub_le_self _ zero_le_one))
  have hkm := (mul_le_mul_of_nonneg_left hm.2 hκ.le).trans hcap
  have hm0 : 0 ≤ B m := le_max_left _ _
  have hm' : B m ≤ m := retained_le_self hκ hα (add_nonneg h.hz hJ) hm.1 hkm
  have hn' : B m ≤ n := by
    refine max_le hn (le_trans ?_ hmodel)
    exact div_le_div_of_nonneg_right (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h.displacement hα)) (sub_nonneg.mpr hkm)) 1) hκ.le
  have hbase : x*m - r*y*n ≤ L P.d*m - r*(L P.d-J)*B m := by
    have h₁ := mul_le_mul_of_nonneg_left hn' (mul_nonneg hr h.hy.1)
    have h₂ := mul_le_mul_of_nonneg_right (show x-J ≤ y from h.gap) (mul_nonneg hr hm0)
    have h₃ := mul_le_mul_of_nonneg_right h.hx.2
      (sub_nonneg.mpr ((mul_le_of_le_one_left hm0 hr1).trans hm'))
    linarith only [h₁,h₂,h₃]
  have hinc : r*(B P.M-B m) ≤ P.M-m := by
    refine (mul_le_mul_of_nonneg_left (retained_increment hκ hm.2 α (z+J)) hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hm.2) (retained_factor P.hd.1 h.hz hα hl)
  have hmax : L P.d*m-r*(L P.d-J)*B m ≤ L P.d*P.M-r*(L P.d-J)*B P.M := by
    linarith only [mul_le_mul_of_nonneg_left hinc hJ', mul_nonneg hJ (sub_nonneg.mpr hm.2)]
  exact (hbase.trans hmax).trans (by
    change L P.d*P.M-z-r*(L P.d-J)*B P.M ≤ P.μ at hdrop
    linarith only [hdrop])

/-- Assemble a dual tariff with an increasing positive-side slope
and a capped negative-side rate. The two slopes have disjoint interiors;
the bound at a zero crossing uses the same residual as on the negative side. -/
theorem controlled_of_dual {P : Plan} {F : ℝ} {B R : ℝ → ℝ}
    (hF : 1 ≤ F) (hFM : F-1 ≤ P.M) (hκ : 0 < κ) (hα : 0 ≤ α)
    (hcap : κ*P.M ≤ 1) (hl : α*L P.d ≤ 1)
    (hr : Continuous R) (hb : ∀ t, HasDerivAt B (R t) t)
    (hrm : ∀ t, R t ∈ Icc 0 P.M) (hr0 : ∀ t, t ≤ 0 → R t = 0)
    (hmodel : ∀ x y, x ≤ y → (1-(1-κ*R y)*exp (α*(y-x)))/κ ≤ R x)
    (hdrop : ∀ z, 0 ≤ z → L P.d*P.M - z - exp (-z)*(L P.d-slack P.d z) *
      retained κ α (z+slack P.d z) P.M ≤ P.μ) :
    Controlled P (fun t => 1+t+positivePrice F t-B (-t))
      (fun t => positiveSlope F t + R (-t)) := by
  have hzero (t : ℝ) (ht : t ≤ 0) : positiveSlope F t = 0 := by
    rw [positiveSlope, max_eq_right (sub_nonpos.mpr (exp_le_one_iff.mpr ht)),
      min_eq_right (sub_nonneg.mpr hF)]
  have hmem (t : ℝ) : positiveSlope F t + R (-t) ∈ Icc 0 P.M := by
    rcases le_total t 0 with ht | ht
    · rw [hzero t ht, zero_add]
      exact hrm _
    rw [hr0 _ (neg_nonpos.mpr ht), add_zero]
    exact ⟨(positiveSlope_mem hF t).1, (positiveSlope_mem hF t).2.trans hFM⟩
  refine ⟨(positiveSlope_continuous F).add (hr.comp continuous_neg), ?_, hmem, ?_⟩
  · intro t
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id' t).neg
    have hd := ((hasDerivAt_id' t).const_add 1).add (positivePrice_hasDerivAt hF t)
    convert hd.sub ((hb (-t)).comp t hneg) using 1
    · rfl
    · ring
  intro z x y a b h
  apply pair_drop h hκ hα hcap hl (hmem a) (hmem b).1 _ (hdrop z h.hz)
  rcases le_total a 0 with ha | ha
  · rw [hzero a ha, zero_add]
    have hd := hmodel (-b) (-a) (neg_le_neg h.move)
    rw [neg_sub_neg] at hd
    exact hd.trans (le_add_of_nonneg_left (positiveSlope_mem hF b).1)
  have hu := retained_le_self hκ hα (sub_nonneg.mpr h.move) (hmem a).1
    ((mul_le_mul_of_nonneg_left (hmem a).2 hκ.le).trans hcap)
  refine (le_max_right _ _).trans (hu.trans ?_)
  rw [hr0 _ (neg_nonpos.mpr ha), hr0 _ (neg_nonpos.mpr (ha.trans h.move)), add_zero, add_zero]
  exact positiveSlope_mono F h.move

end JointEntropy.Pairing
