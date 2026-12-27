import JointEntropy.HexRoofDefs

/-! six-height-dual.md §3. Both caps share the same argument. For short
columns we use the growth of the reward, not the slope of the minimum;
no positive lower bound on the right-hand cap k is needed. -/
noncomputable section
open Set
namespace JointEntropy.Hex

variable {a m k c q t x : ℝ}

def oldRoof (a m u : ℝ) := min (7*u) (min (2*reward a m u) (1-u))

theorem roof_continuous (a m k : ℝ) : Continuous (roof a m k) := by
  unfold roof reward
  fun_prop

theorem oldRoof_continuous (a m : ℝ) : Continuous (oldRoof a m) := by
  unfold oldRoof reward
  fun_prop

private def capRoof (a m k c u : ℝ) := min (c*u) (min (2*reward a m u) (k*(1-u)))

private theorem roof_concave (ha : 0 ≤ a) (hm : 0 ≤ m) (hk : 0 ≤ k) (hc : 0 ≤ c) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (capRoof a m k c) := by
  have hI : Convex ℝ (Icc (0:ℝ) 1) := convex_Icc _ _
  have hH := H_concave.subset (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ hx => hx.1) hI
  have hJ : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun u => u*(1-u)) := by
    have hsq := (convexOn_pow (𝕜 := ℝ) 2).subset
      (show Icc (0:ℝ) 1 ⊆ Ici 0 from fun _ hx => hx.1) hI
    rw [show (fun u : ℝ => u*(1-u)) = id - (fun u => u^2) by
      funext u; simp only [Pi.sub_apply, id_eq]; ring]
    exact (concaveOn_id hI).sub hsq
  have hR : ConcaveOn ℝ (Icc (0:ℝ) 1) (reward a m) :=
    (hH.smul ha).add (hJ.smul hm)
  have hL : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun u => c*u) := (concaveOn_id hI).smul hc
  have hK : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun u => k*(1-u)) :=
    ((concaveOn_const (1:ℝ) hI).sub (convexOn_id hI)).smul hk
  exact hL.inf ((hR.smul (by norm_num : (0:ℝ) ≤ 2)).inf hK)

private theorem entropy_ge_quad (hq : q ∈ Icc (0:ℝ) 1) : q*(1-q) ≤ H q := by
  rw [H_eq_mul_G, mul_comm q]
  exact mul_le_mul_of_nonneg_left (le_G hq) (sub_nonneg.mpr hq.2)

private theorem entropy_small (hq : 0 < q) (hq' : q ≤ 0.1) : Real.log q ≤ -2 := by
  have he := Real.log_le_log hq (show q ≤ (2^3:ℝ)⁻¹ by linarith only [hq'])
  rw [Real.log_inv, Real.log_pow, Nat.cast_ofNat] at he
  linarith only [he, Real.log_two_gt_d9]

private theorem entropy_growth (hq : q ∈ Icc (0:ℝ) 0.08) (ht : t ∈ Icc (0:ℝ) q) :
    q-t ≤ H q-H t := by
  rcases ht.1.eq_or_lt with hz | hz
  · rw [← hz, H_zero]
    rcases hq.1.eq_or_lt with h | h
    · rw [← h, H_zero]
    unfold H Real.negMulLog
    linarith only [mul_le_mul_of_nonneg_left
      (entropy_small h (hq.2.trans (by norm_num))) h.le, h]
  have h := hz.trans_le ht.2
  have hd := Real.log_le_sub_one_of_pos (div_pos h hz)
  rw [Real.log_div h.ne' hz.ne', le_sub_iff_add_le, le_div_iff₀ hz] at hd
  have he := entropy_small h (hq.2.trans (by norm_num))
  unfold H Real.negMulLog
  linarith only [hd, mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.2)]

private theorem roof_below (a m k c t : ℝ) : capRoof a m k c t ≤ 2*reward a m t :=
  (min_le_right _ _).trans (min_le_left _ _)

private theorem roof_small (ha : 0 ≤ a) (hm : 0 ≤ m) (hs : 0.508 ≤ a+m)
    (hq : q ∈ Icc (0:ℝ) 0.08) (ht : t ∈ Icc (0:ℝ) q) :
    capRoof a m k c t/2 + 0.116*(q-t) ≤ reward a m q := by
  have hgap := sub_nonneg.mpr ht.2
  have hJ : 0.84*(q-t) ≤ q*(1-q)-t*(1-t) := by
    linarith only [mul_nonneg hgap (show 0 ≤ 0.16-q-t by linarith only [hq.2,ht.2])]
  have hH : 0.84*(q-t) ≤ H q-H t := by linarith only [entropy_growth hq ht,hgap]
  have h := roof_below a m k c t
  unfold reward at h ⊢
  linarith only [h, mul_le_mul_of_nonneg_left hJ hm, mul_le_mul_of_nonneg_left hH ha,
    mul_le_mul_of_nonneg_right hs hgap, hgap]

private theorem roof_large (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hk : k/2 ≤ 0.90*(a+m)) (hc : 0.116*c ≤ 0.90*(a+m))
    (hq : q ∈ Icc (0.90:ℝ) 1) (ht : t ∈ Icc (0:ℝ) (1-q)) :
    capRoof a m k c (1-t)/2 + 0.116*capRoof a m k c (1-q-t) ≤ reward a m q := by
  have hR : capRoof a m k c (1-t) ≤ k*t := by
    refine ((min_le_right _ _).trans (min_le_right _ _)).trans_eq ?_
    rw [sub_sub_cancel]
  have hL : capRoof a m k c (1-q-t) ≤ c*(1-q-t) := min_le_left _ _
  have hJ := mul_le_mul_of_nonneg_right hq.1 (sub_nonneg.mpr hq.2)
  have hH := entropy_ge_quad (q := q) ⟨by linarith only [hq.1], hq.2⟩
  unfold reward
  linarith only [hR, hL, mul_le_mul_of_nonneg_right hk ht.1,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hJ hm, mul_le_mul_of_nonneg_left (hJ.trans hH) ha]

private theorem entropy_peak (hx : 0 ≤ x) : H x ≤ 0.38 := by
  have ht := H_le (mul_nonneg hx (Real.exp_pos 1).le)
  rw [H_mul, show H (Real.exp 1) = -Real.exp 1 by
    simp only [H, Real.negMulLog_def, Real.log_exp, mul_one]] at ht
  apply le_of_mul_le_mul_left _ (Real.exp_pos 1)
  linarith only [ht, Real.exp_one_gt_d9]

/-- On the middle interval one uniform bound suffices both for the
suffix and for an arbitrary point of the capped function. -/
private theorem roof_middle (ha : 0 ≤ a) (hm : 0 ≤ m) (hq : q ∈ Icc (0.08:ℝ) 0.90)
    {w : ℝ} (hw : w ∈ Icc (0:ℝ) 0.116) (hx : 0 ≤ x) :
    w*capRoof a m k c x ≤ reward a m q := by
  have hq₀ : 0 < q := lt_of_lt_of_le (by norm_num) hq.1
  have hq₁ : q ≤ 1 := hq.2.trans (by norm_num)
  have hJ : 0.07 ≤ q*(1-q) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hq.2), hq.1]
  have hH : 0.09 ≤ H q := by
    rcases le_total q 0.1 with h | h
    · unfold H Real.negMulLog
      linarith only [mul_le_mul_of_nonneg_left (entropy_small hq₀ h) hq₀.le, hq.1]
    · refine le_trans ?_ (entropy_ge_quad ⟨hq₀.le,hq₁⟩)
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hq.2)]
  have hi : capRoof a m k c x ≤ 2*(a*0.38+m*0.25) :=
    (roof_below _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (entropy_peak hx) ha)
        (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg (x-0.5)]) hm)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hi hw.1).trans
    ((mul_le_mul_of_nonneg_right hw.2 (by positivity)).trans ?_)
  unfold reward
  linarith only [ha, hm, mul_le_mul_of_nonneg_left hH ha, mul_le_mul_of_nonneg_left hJ hm]

private theorem cap_domination (ha : 0 ≤ a) (hm : 0 ≤ m) (hs : 0.508 ≤ a+m)
    (hk : k ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 7)
    (hr : k/2 ≤ 0.90*(a+m)) (hl : 0.116*c ≤ 0.90*(a+m)) :
    Domination (capRoof a m k c) a m := by
  refine ⟨roof_concave ha hm hk.1 hc.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [capRoof, reward, min_eq_left hk.1]
  · simp [capRoof, reward, min_eq_right hc.1]
  · intro q hq
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans
      (mul_le_of_le_one_left (sub_nonneg.mpr hq.2) hk.2)
  · intro q hq
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hc.2 hq.1)
  · exact fun _ hq _ ht => roof_small ha hm hs hq ht
  · exact fun _ hq _ ht => roof_large ha hm hr hl hq ht
  · intro q hq
    exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
        ((roof_below a m k c q).trans_eq (mul_comm _ _)),
      roof_middle ha hm hq (by norm_num) (sub_nonneg.mpr (hq.2.trans (by norm_num))),
      fun _ hx => roof_middle ha hm hq (by norm_num) hx.1⟩

theorem roof_domination (hv : ValidRoof a m k) : Domination (roof a m k) a m :=
  cap_domination (c := 3) hv.ha hv.hm hv.hsum hv.hk (by norm_num) hv.hcap
    (by linarith only [hv.hsum])

theorem oldRoof_domination (ha : 0 ≤ a) (hm : 0 ≤ m) (hsum : 0.91 ≤ a+m) :
    Domination (oldRoof a m) a m := by
  have h := cap_domination (k := 1) (c := 7) ha hm (by linarith only [hsum])
    (by norm_num) (by norm_num) (by linarith only [hsum]) (by linarith only [hsum])
  rw [show oldRoof a m = capRoof a m 1 7 by
    funext x; simp only [oldRoof, capRoof, one_mul]]
  exact h

end JointEntropy.Hex
