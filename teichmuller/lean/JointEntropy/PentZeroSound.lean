import JointEntropy.PentZeroCheck

noncomputable section
open Real Set JointEntropy.Cross
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

open JointEntropy.Cert
def Goal (m : Band) (p L t v : ℝ) :=
  let T := val m.tau
  let M := val m.top
  let R := remainder p t v (2*√(1/L)) 0
  if m.mode = 0 then R ≤ L+(1-t)*√(val m.fee*L)
  else if m.mode = 1 then ∀ u ∈ Icc (T*L) L, R ≤ L-T*L+u+v*rootPrice L u
  else ∀ u ∈ Icc T M, R ≤ L-T+u+v*logPrice M u

theorem affine {f : ℝ → ℝ} (ha : a ≤ u) (hb : u ≤ b)
    (he : (b-u)*f a+(u-a)*f b = (b-a)*f u) : min (f a) (f b) ≤ f u := by
  rcases (ha.trans hb).eq_or_lt with h|h
  · rw [show u = a by linarith];exact min_le_left _ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [he,mul_le_mul_of_nonneg_left (min_le_left (f a) (f b)) (sub_nonneg.mpr hb),
    mul_le_mul_of_nonneg_left (min_le_right (f a) (f b)) (sub_nonneg.mpr ha)]

theorem root_cost {T l H g : ℝ} (hL : L ∈ Icc l H) (hl : 0 < L)
    (hT : T ∈ Ioc (0:ℝ) 1) (hu : u ∈ Icc (T*L) L) (hg : 0 < g)
    (ha : a ∈ Icc (0:ℝ) v) (hat : v ≤ t) (hd : D ≤ 2*√(1/L)) :
    (1-T)*l + min (Root g a (T*l)) (Root g a H) - 0.6*a*D + (D-2*√(1/L))*t ≤
      L-T*L+u+v*rootPrice L u := by
  have hu₀ := (mul_pos hT.1 hl).trans_le hu.1
  have h₁ := affine (f := Root g a) ((mul_le_mul_of_nonneg_left hL.1 hT.1.le).trans hu.1)
    (hu.2.trans hL.2) (by unfold Root;ring)
  have h₂ := mul_le_mul_of_nonneg_left (root_support hu₀ hg) (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.6) ha.1)
  have h₃ := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr (Real.sqrt_le_sqrt (one_div_le_one_div_of_le hu₀ hu.2)))
  have h₄ := mul_le_mul_of_nonneg_right hd (show 0 ≤ t-0.6*a by linarith only [ha.2,ha.1,hat])
  unfold Root at h₁ ⊢; unfold rootPrice
  rw [pow_succ,sq] at h₂
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hL.1 (sub_nonneg.mpr hT.2)]

theorem log_cost {T l M g j : ℝ} (hL : l ≤ L) (hT : 0 < T) (hu : u ∈ Icc T M)
    (hg : 0 < g) (hj : j ≤ log g) (ha : a ∈ Icc (0:ℝ) v) :
    l-T + min (LogCut g j a M T) (LogCut g j a M M) ≤ L-T+u+v*logPrice M u := by
  have hu₀ := hT.trans_le hu.1
  have h₁ := affine (f := LogCut g j a M) hu.1 hu.2 (by unfold LogCut; ring)
  have h₂ := log_support hu₀ hg (hu₀.trans_le hu.2)
  have h₃ := mul_le_mul_of_nonneg_left (show 1+j-g*u/M ≤ log (M/u) by linarith) ha.1
  have h₄ := mul_le_mul_of_nonneg_right ha.2 (log_nonneg ((one_le_div hu₀).mpr hu.2))
  unfold LogCut at h₁ ⊢; unfold logPrice
  linarith only [h₁,h₂,h₃,h₄,hL]

theorem checked_goal {m : Band} {Y : Box} {d x n g j : ℕ} (hp : p ∈ Ioc (1:ℝ) 9.411)
    (hl : 0 < L) (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t)
    (hT : val m.tau ∈ Ioc (0:ℝ) 1) (hy : insideBox Y L v) (hb : val Y.b ≤ 1)
    (hc : check m Y d x n g j = true) : Goal m p L t v := by
  simp only [check,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hd,hD⟩,hx⟩,hn⟩,hc⟩ := hc
  have hx₀ := (point x).pos hx
  have hD₀ := (point d).pos hd
  have h₀ := ((point d).mul (point d) |>.mul (point Y.h)).le c4000 hD
  have hd₁ : val d ≤ 2*√(1/L) := by
    suffices h : val d/2 ≤ √(1/L) by linarith
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ hl]
    linarith only [h₀,mul_le_mul_of_nonneg_left hy.1.2 (mul_pos hD₀ hD₀).le]
  have hn₀ : -log (val x) ≤ val n := by
    rw [neg_le,← Real.exp_le_exp,Real.exp_neg,Real.exp_log hx₀]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr (by exact c1000.le ((point x).mul (point n).exp) hn)
  have hω := smooth hp ⟨hv.1,hy.2.2⟩ hb
  have ha : val Y.a ∈ Icc (0:ℝ) v := ⟨val_nn _,hy.2.1⟩
  let C := if m.mode = 0 then pt g else q 0
  let c := if m.mode = 0 then val g else (0:ℝ)
  let W := upperI (pt Y.b) - C
  have hC : C.Holds c := by unfold C c;split;exact point _;exact c0
  have hW := (hup (point Y.b)).sub hC
  have pay {B : I} {z : ℝ} (hB : B.Holds z)
      (h : (tangentI W (pt d) (pt Y.a) (pt x) (pt n) (pt Y.a)).le B = true ∧
        (tangentI W (pt d) (pt Y.a) (pt x) (pt n) (q 1000)).le B = true) :
      remainder p t v (val d) 0 ≤ z+(1-t)*c := by
    have he {U : I} {r : ℝ} (hr : U.Holds r) := hline hW (point d) (point Y.a) (point x) (point n) hr
    exact tangent ha hv.2 ht hx₀ hn₀ (by simpa only [sub_add_cancel] using hω :
      1.001*ω p v ≤ omegaUp (val Y.b)-c+c) ((he (point Y.a)).le hB h.1) ((he c1000).le hB h.2)
  have heq : remainder p t v (2*√(1/L)) 0 = remainder p t v (val d) 0 + (val d-2*√(1/L))*t := by
    unfold remainder; ring
  have hmono := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hd₁) ht.1.le
  unfold Goal; dsimp only
  by_cases e : m.mode = 0
  · simp only [e,ite_true,Bool.and_eq_true] at hc ⊢
    simp only [W,C,e,ite_true] at pay
    have hsq := ((point g).mul (point g)).le ((point m.fee).mul (point Y.l)) hc.1
    have hg : val g ≤ √(val m.fee*L) := le_sqrt_of_sq_le (by
      rw [sq];exact hsq.trans (mul_le_mul_of_nonneg_left hy.1.1 (val_nn _)))
    have h := pay (point Y.l) hc.2
    rw [show c = val g from ite_eq_left e] at h
    linarith only [h,heq,hmono,hy.1.1,mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht.2)]
  simp only [W,C,e,ite_false] at pay
  have hz : c = 0 := ite_eq_right e
  simp only [e,ite_false] at hc ⊢
  by_cases e₁ : m.mode = 1
  · simp only [e₁,ite_true,Bool.and_eq_true] at hc ⊢
    intro u hu
    have hh {U : I} {r : ℝ} (hr : U.Holds r) := hsupp (point g) (point Y.a) hr
    have h := pay (((c1000.sub (point m.tau)).mul (point Y.l) |>.add
      ((hh ((point m.tau).mul (point Y.l))).cap (hh (point Y.h)))).sub
      ((c600.mul (point Y.a)).mul (point d))) hc.2
    rw [hz,mul_zero,add_zero] at h
    rw [heq]
    exact (add_le_add h le_rfl).trans (root_cost hy.1 hl hT hu ((point g).pos hc.1) ha hv.2 hd₁)
  simp only [e₁,ite_false,Bool.and_eq_true] at hc ⊢
  intro u hu
  have hg := (point g).pos hc.1.1
  have hj := (Real.le_log_iff_exp_le hg).mpr ((point j).exp.le (point g) hc.1.2)
  have hh {U : I} {r : ℝ} (hr : U.Holds r) := hlog (point g) (point j) (point Y.a) (point m.top) hr
  have h := pay (((point Y.l).sub (point m.tau)).add ((hh (point m.tau)).cap (hh (point m.top)))) hc.2
  rw [hz,mul_zero,add_zero] at h
  exact (heq.le.trans (add_le_of_le_of_nonpos h hmono)).trans (log_cost hy.1.1 hT.1 hu hg hj ha)

end JointEntropy.Grid.PentProjection.Zero
