import JointEntropy.PentCapacity
import JointEntropy.PentWallHoles
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Five
variable {d m : ℕ} {p v : ℝ}
theorem gamma_mem (hp : 1 < p) : gamma p ∈ Ioc (0:ℝ) 1 :=
  ⟨gamma_pos hp,sub_le_self _ (one_div_nonneg.mpr (zero_lt_one.trans hp).le)⟩
theorem gain (hp : 1 < p) (hv : v ∈ Icc (0:ℝ) 1) {c : Pt d} (hc : 0 ≤ c)
    (z : Pt d) {s : ℝ} (hs : 0 ≤ s) :
    v*rootCost p c 0 z + dualGain (gamma p) v*s ≤ 2*rootCost p c s z-rootCost p c 0 z := by
  have hp0 := zero_lt_one.trans hp
  have hg := gamma_pos hp
  have he : Real.conjExponent p = 1/gamma p := by
    rw [Real.conjExponent,gamma];field_simp
  let a := (1+v)/2
  let b := 1-a^(1/gamma p)
  have ha : 0 ≤ a := by unfold a;linarith only [hv.1]
  have hb : 0 ≤ b := sub_nonneg.mpr (Real.rpow_le_one ha (by unfold a;linarith only [hv.2]) (by positivity))
  have hZ := powerSum_nonneg p hc z
  have h := PentCapacity.dual (x := (powerSum p c z)^(1/p)) hp (by positivity) hs ha (Real.rpow_nonneg hb (gamma p)) (by
    rw [he,← Real.rpow_mul hb,mul_one_div_cancel hg.ne',Real.rpow_one];unfold b;linarith)
  rw [one_div p,Real.rpow_inv_rpow hZ hp0.ne',add_comm (powerSum p c z)] at h
  rw [rootCost,rootCost,Real.zero_rpow hp0.ne',zero_add,dualGain,one_div p]
  unfold b a at h
  linarith only [h]
theorem row_point [NeZero m] (hp : 1 < p) (hv : v ∈ Icc (0:ℝ) 1) {c : Pt d} (hc : 0 ≤ c)
    (z : Pt d) (S : Set (Fin m)) :
    (if 0 < volume.real (strip S) then tab p c S z 1 else 0) +
      v*(if 0 < height 0.173 (strip S) then tab p c (∅ : Set (Fin m)) z 1 else 0) + dualGain (gamma p) v * left S ≤
      fence S (fun t => rootCost p c t z) := by
  let w := fun t => rootCost p c t z
  have hp0 := (zero_lt_one.trans hp).le
  have hpow := powerSum_nonneg p hc z
  have hz : 0 ≤ w 0 := Real.rpow_nonneg (add_nonneg (Real.rpow_nonneg le_rfl _) hpow) _
  have hw : MonotoneOn w (Ici 0) := by
    intro s hs t _ hst
    exact Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hs _) hpow)
      (add_le_add_left (Real.rpow_le_rpow hs hst hp0) _) (div_nonneg zero_le_one hp0)
  by_cases h : 0 < height 0.173 (strip S)
  · have hy : 0 < volume.real (strip S) := by rw [strip_volume]; exact MinAxis.bad_nonempty h
    have hh := (fence_join_left h).choose_spec
    have ht := gain hp hv hc z hh.2.1.le
    have hf := hh.2.2.2 w hw hz
    rw [ite_eq_left hy,ite_eq_left h,left,dite_eq_left (show MinAxis.bad S from h),
      show tab p c (∅ : Set (Fin m)) z 1 = w 0 by simp [tab,Site.join,w],tab]
    unfold w at hf ⊢
    linarith only [hf,ht]
  have he := fence_join hw hz S
  rw [ite_eq_right h,add_zero] at he
  rw [ite_eq_right h,left,dite_eq_right (show ¬MinAxis.bad S from h),mul_zero,mul_zero,add_zero,add_zero]
  exact he
end JointEntropy.Grid.PentWall
