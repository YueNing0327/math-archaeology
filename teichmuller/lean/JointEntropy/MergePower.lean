import JointEntropy.MergeDefs
import JointEntropy.MergeOrder

/-! Mixing a tangential and a fixed power before taking the positive
p-th root. No order or size restriction on the remaining coordinates. -/
noncomputable section
open Teichmuller Set
namespace JointEntropy.Grid
variable {d : ℕ} {p : ℝ} {c : Pt (d+1)} {a : Table (d+2)}

private theorem merge_sum (hc : 0 ≤ c) (i : Fin (d+1)) {t : ℝ} (ht : 0 ≤ t)
    (p : ℝ) (y : Pt d) :
    powerSum p c (i.insertNth t y) =
      c i * t^p + (1+c i)*powerSum p (merged c i) y := by
  have h : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  rw [powerSum, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
    abs_of_nonneg ht, powerSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.insertNth_apply_succAbove, merged, ← mul_assoc, mul_div_cancel₀ _ h.ne']

/-- An arbitrary nonnegative inserted coordinate t, not just t=1. This
also applies to a merged row in a first-layer projection. -/
theorem merged_root_mix (hp : 1 ≤ p) (hc : 0 ≤ c) (i : Fin (d+1))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Pt d) :
    let θ := tilt c i
    let b := merged c i
    boost p c i * ((1-θ)*rootCost p b s y + θ*rootCost p b t y) ≤
      rootCost p c s (i.insertNth t y) := by
  intro θ b
  let Z := powerSum p b y
  have hf : 0 < 1+c i := add_pos_of_pos_of_nonneg zero_lt_one (hc i)
  have hθ : 0 ≤ θ := div_nonneg (hc i) hf.le
  have hθ' : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_one hf).mpr (le_add_of_nonneg_left zero_le_one))
  have hb : 0 ≤ b := fun j => div_nonneg (hc _) hf.le
  have hZ : 0 ≤ Z := powerSum_nonneg p hb y
  have hA : 0 ≤ s^p+Z := add_nonneg (Real.rpow_nonneg hs _) hZ
  have hB : 0 ≤ t^p+Z := add_nonneg (Real.rpow_nonneg ht _) hZ
  have hp0 := zero_lt_one.trans_le hp
  have h := (Real.concaveOn_rpow (div_nonneg zero_le_one hp0.le) ((div_le_one hp0).mpr hp)).2
    (mem_Ici.mpr hA) (mem_Ici.mpr hB) hθ' hθ (sub_add_cancel 1 θ)
  simp only [smul_eq_mul] at h
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hf.le (1/p))).trans_eq ?_
  rw [← Real.mul_rpow hf.le (add_nonneg (mul_nonneg hθ' hA) (mul_nonneg hθ hB)),
    rootCost, merge_sum hc i ht]
  apply congrArg (fun r : ℝ => r^(1/p))
  change (1+c i)*((1-θ)*(s^p+Z)+θ*(t^p+Z)) = s^p + (c i*t^p + (1+c i)*Z)
  have hmul : (1+c i)*θ = c i := mul_div_cancel₀ _ hf.ne'
  rw [mul_add, ← mul_assoc, ← mul_assoc (1+c i) θ, mul_sub, hmul]
  ring

/-- Delete the wall coordinate and the active axis in either order.
The normalizing diagonal entry is the original one, on the active axis. -/
theorem tangent_normalize (ha : Positive a) (p : ℝ) (k : Fin (d+2)) (i : Fin (d+1))
    {s : ℝ} (hs : 0 ≤ s) (y : Pt d) :
    tangentFee a p k i (i.insertNth s y) = selfScale a k i p *
      rootCost p (core a k i) s ((crossIndex k i).insertNth 1 y) := by
  let x : Pt (d+2) := k.insertNth 1 (i.insertNth s y)
  let z : Pt (d+1) := (crossIndex k i).insertNth 1 y
  have hx : x (axis k i) = s := by
    simp only [x, axis, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  have he (j : Fin (d+1)) : x ((axis k i).succAbove j) = z j := by
    revert j
    refine (crossIndex k i).forall_iff_succAbove.mpr ⟨?_, ?_⟩
    · rw [cross_eq]
      simp only [x, z, Fin.insertNth_apply_same]
    · intro j
      rw [side_eq]
      simp only [x, z, side, Fin.insertNth_apply_succAbove]
  have hdiag := ha (axis k i) (axis k i)
  have hn : 0 ≤ s^p + powerSum p (core a k i) z :=
    add_nonneg (Real.rpow_nonneg hs _) (powerSum_nonneg p (relative_nonneg ha _) _)
  change weight a p (axis k i) x = selfScale a k i p * rootCost p (core a k i) s z
  rw [weight, selfScale, rootCost, ← Real.mul_rpow hdiag.le hn]
  apply congrArg (fun r : ℝ => r^(1/p))
  rw [Fin.sum_univ_succAbove _ (axis k i), hx, abs_of_nonneg hs, mul_add, powerSum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [he, core, relative, ← mul_assoc, mul_div_cancel₀ _ hdiag.ne']

theorem tangent_mix (ha : Positive a) (hp : 1 < p)
    (k : Fin (d+2)) (i : Fin (d+1)) {s : ℝ} (hs : 0 ≤ s) (y : Pt d) :
    let θ := tilt (core a k i) (crossIndex k i)
    let b := baseCoeff a k i
    fullScale a k i p * ((1-θ)*rootCost p b s y + θ*rootCost p b 1 y) ≤
      tangentFee a p k i (i.insertNth s y) := by
  intro θ b
  rw [tangent_normalize ha p k i hs, fullScale, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (merged_root_mix hp.le (relative_nonneg ha _) (crossIndex k i) hs zero_le_one y)
    (Real.rpow_nonneg (ha _ _).le _)

end JointEntropy.Grid

