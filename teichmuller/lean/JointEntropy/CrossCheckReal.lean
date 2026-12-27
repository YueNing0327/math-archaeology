import JointEntropy.CrossCheckDefs
import JointEntropy.IntervalOps

/-! Soundness of the real enclosures in the minimum-coordinate checker. -/
namespace JointEntropy.Cross.Check
open JointEntropy.Cert

variable {X Y L C : I} {x y l : ℝ}

theorem mx_sound (hx : X.Holds x) (hy : Y.Holds y) : (mx X Y).Holds (max x y) := by
  have h := (hx.neg.cap hy.neg).neg
  rcases le_total x y with hxy|hxy
  · rw [min_eq_right (neg_le_neg hxy), neg_neg] at h
    rw [max_eq_right hxy]
    exact h
  · rw [min_eq_left (neg_le_neg hxy), neg_neg] at h
    rw [max_eq_left hxy]
    exact h

theorem tiny_sound : tiny.Holds (1/64) := by
  unfold tiny
  convert (holds_q 1000).div (holds_q 64000) using 1
  norm_num

private theorem third_sound : third.Holds (1/6) := by
  unfold third
  convert (holds_q 1000).div (holds_q 6000) using 1
  norm_num

private theorem gam_sound : gam.Holds γ := by
  unfold gam
  convert (holds_q 121000).div (holds_q 131000) using 1
  norm_num [γ]

private theorem qOne : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem qTen : (q 10000).Holds 10 := by convert holds_q 10000 using 1; norm_num

private theorem pow13_sound (hx : X.Holds x) : (pow13 X).Holds (x^13) := by
  have h₂ := hx.mul hx
  have h₄ := h₂.mul h₂
  unfold pow13
  dsimp only
  convert ((h₄.mul h₄).mul h₄).mul hx using 1
  ring

theorem omega_sound (hx : X.Holds x) : (omegaI X).Holds (upper x) := by
  have qNine : (q 9000).Holds 9 := by convert holds_q 9000 using 1; norm_num
  have hu := qOne.sub hx
  rw [upper, pow_succ (1-x) 13]
  exact gam_sound.mul (qOne.sub
    ((qTen.mul ((pow13_sound hu).mul hu)).div (qOne.add (qNine.mul hu))))

theorem hlow_sound (hl : L.Holds l) (hx : X.Holds x) : (hLow L X).Holds (floorH l x) := by
  have ht := hx.cap third_sound
  exact (gam_sound.mul (qOne.sub
    ((pow13_sound (qOne.sub ht)).mul (qOne.sub (ht.div qTen))))).sub (hl.mul ht)

/-- A box crossing the cutoff without a certified comparison is marked
invalid; no claim on its upper envelope is used by the checker. -/
theorem htop_sound (hl : L.Holds l) (hc : C.Holds (Cross.cap l)) (hx : X.Holds x) :
    (hTop L C X).Holds (topH l x) := by
  unfold hTop topH
  split
  · rename_i h
    rw [ite_eq_left (hx.le third_sound h)]
    exact hc.cap ((omega_sound hx).sub (hl.mul hx))
  · split
    · rename_i h
      rw [ite_eq_right (not_le.mpr (third_sound.lt hx h))]
      exact hc
    · intro h
      cases h

theorem ulow_sound (hx : X.Holds x) : (uLow X).Holds (floorU x) := by
  have h₀ : (q 300).Holds 0.30 := by convert holds_q 300 using 1; norm_num
  have h₃ : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
  have h₄ : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
  have ht := qOne.sub hx
  rw [floorU, sq]
  exact h₀.cap ((h₃.mul (ht.mul ht)).div h₄)

end JointEntropy.Cross.Check
