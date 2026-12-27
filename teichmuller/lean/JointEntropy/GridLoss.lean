import JointEntropy.GridNormalDefs

/-!
The actual normal loss on a closed cube. Its decreasing differences come
from convexity of the discount in the total power, not from concavity with
respect to the coordinates themselves.
-/

open Set Function
namespace JointEntropy.Grid

variable {d : ℕ} {p : ℝ} {c : Pt d}

theorem powerSum_nonneg (p : ℝ) (hc : 0 ≤ c) (x : Pt d) :
    0 ≤ powerSum p c x :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) _)

private theorem power_mono (hp : 1 < p) (hc : 0 ≤ c) {x y : Pt d}
    (hx : 0 ≤ x) (hxy : x ≤ y) : powerSum p c x ≤ powerSum p c y := by
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hc k)
  have hxk : 0 ≤ x k := hx k
  rw [abs_of_nonneg hxk, abs_of_nonneg (hxk.trans (hxy k))]
  exact Real.rpow_le_rpow hxk (hxy k) (zero_le_one.trans hp.le)

private theorem exponent_neg (hp : 1 < p) : -gamma p ≤ 0 := by
  have hp0 := zero_lt_one.trans hp
  exact neg_nonpos.mpr (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le))

theorem loss_continuous (hp : 1 < p) (hc : 0 ≤ c) : Continuous (loss p c) := by
  have hcont : Continuous (powerSum p c) := by
    unfold powerSum
    refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
    exact (continuous_apply k).abs.rpow_const (fun _ ↦ Or.inr (zero_le_one.trans hp.le))
  unfold loss disc
  refine continuous_const.sub ((continuous_const.add hcont).rpow_const ?_)
  exact fun x ↦ Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p hc x)).ne'

theorem loss_mono (hp : 1 < p) (hc : 0 ≤ c) :
    MonotoneOn (loss p c) (Icc 0 1) := by
  intro x hx y _ hxy
  exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos
    (add_pos_of_pos_of_nonneg zero_lt_one (powerSum_nonneg p hc x))
    (add_le_add_right (power_mono hp hc hx.1 hxy) 1) (exponent_neg hp)) 1

/-- A negative multiple of log is convex; exponentiation preserves this. -/
theorem disc_convex (hp : 1 < p) : ConvexOn ℝ (Ici 0) (disc p) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 0 < 1+x := add_pos_of_pos_of_nonneg zero_lt_one hx
  have hy' : 0 < 1+y := add_pos_of_pos_of_nonneg zero_lt_one hy
  have hxy : 0 < 1+(a*x+b*y) := add_pos_of_pos_of_nonneg zero_lt_one
    (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr hx') (mem_Ioi.mpr hy') ha hb hab
  have hexp := convexOn_exp.2 (mem_univ (Real.log (1+x) * -gamma p))
    (mem_univ (Real.log (1+y) * -gamma p)) ha hb hab
  simp only [smul_eq_mul] at hlog hexp ⊢
  rw [show a*(1+x)+b*(1+y) = 1+(a*x+b*y) by linarith only [hab]] at hlog
  unfold disc
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos hx', Real.rpow_def_of_pos hy']
  apply le_trans _ hexp
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonpos_right hlog (exponent_neg hp)]

/-- Swapping the two k-th coordinate values preserves the sum of the
two powers. The crossed pair lies between the uncrossed extremes. -/
theorem loss_dr (hp : 1 < p) (hc : 0 ≤ c) : DR (loss p c) := by
  intro k x y hx _ hxy s t hs hst _
  have h0 : 0 ≤ update x k s := by
    intro i
    rw [Pi.zero_apply, update_apply]
    split
    · exact hs
    · exact hx.1 i
  have h1 : update x k s ≤ update y k s := by
    intro i
    rw [update_apply, update_apply]
    split
    · exact le_rfl
    · exact hxy i
  have h2 : update x k s ≤ update x k t := by
    intro i
    rw [update_apply, update_apply]
    split
    · exact hst
    · exact le_rfl
  have heq : powerSum p c (update y k s) + powerSum p c (update x k t) =
      powerSum p c (update x k s) + powerSum p c (update y k t) := by
    unfold powerSum
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = k
    · subst i; simp
    · simp only [update_of_ne hi, add_comm]
  have h := convex_pair (disc_convex hp) (powerSum_nonneg p hc _) (power_mono hp hc h0 h1)
    (power_mono hp hc h0 h2) heq
  unfold loss
  linarith only [h]

/-- On the segment from zero to the full power, loss dominates its chord. -/
private theorem loss_segment (hp : 1 < p) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u/v * (1-disc p v) ≤ 1-disc p u := by
  rcases (hu.trans huv).eq_or_lt with h | hv
  · have hu0 : u = 0 := by linarith only [hu, huv, h]
    simp [hu0, disc]
  have ht := div_nonneg hu hv.le
  have ht' := sub_nonneg.mpr ((div_le_one hv).mpr huv)
  have h := (disc_convex hp).2 (mem_Ici.mpr hv.le) (mem_Ici.mpr (le_refl (0:ℝ)))
    ht ht' (by ring)
  have hd : disc p 0 = 1 := by simp [disc]
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ hv.ne', hd] at h
  linarith only [h]

/-- The full power can vanish, including for a zero coefficient vector.
At that endpoint the shares and the total loss are both zero. -/
theorem loss_chord (hp : 1 < p) (hc : 0 ≤ c) (x : Pt d) {l : Pt d}
    (hl : l ∈ Icc 0 1) :
    ∑ k, share p c x k * (l k)^p ≤ loss p c (fun k ↦ x k*l k) := by
  have heq : powerSum p c (fun k ↦ x k*l k) = ∑ k, c k * |x k|^p * (l k)^p := by
    unfold powerSum
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ l k from hl.1 k),
      Real.mul_rpow (abs_nonneg _) (hl.1 k), mul_assoc]
  have hle : powerSum p c (fun k ↦ x k*l k) ≤ powerSum p c x := by
    rw [heq]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right
      (mul_nonneg (hc k) (Real.rpow_nonneg (abs_nonneg _) _)) ?_
    exact Real.rpow_le_one (hl.1 k) (hl.2 k) (zero_le_one.trans hp.le)
  refine le_trans (le_of_eq ?_) (loss_segment hp (powerSum_nonneg p hc _) hle)
  rw [heq, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold share loss
  ring

end JointEntropy.Grid
