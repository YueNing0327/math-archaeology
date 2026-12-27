import JointEntropy.PentCreditPlane

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {w x : ℝ}
def baseMass (w : ℝ) := if w ≤ 1 then 0.5-1.041/6*w^2+0.0171*w^7 else 1.061/(3*w)-0.009/w^9
def baseShare (w : ℝ) := if w ≤ 1 then 1-0.509*w+0.0163*w^7 else 0.514/w
def tri (a b c : ℝ) (i j k : ℕ) (x : ℝ) := a*x^i+b*x^j+c*x^k
theorem tri_cont (a b c : ℝ) (i j k : ℕ) : Continuous (tri a b c i j k) := by unfold tri; fun_prop
theorem tri_int (a b c : ℝ) (i j k : ℕ) (w : ℝ) :
    (∫ x in (0:ℝ)..w, tri a b c i j k x) =
    a*(w^(i+1)/(i+1:ℝ)) + b*(w^(j+1)/(j+1:ℝ)) + c*(w^(k+1)/(k+1:ℝ)) := by
  have h (s : ℝ) (n : ℕ) : IntervalIntegrable (fun x => s*x^n) volume 0 w :=
    (show Continuous (fun x : ℝ => s*x^n) by fun_prop).intervalIntegrable _ _
  unfold tri
  rw [intervalIntegral.integral_add ((h a i).add (h b j)) (h c k),intervalIntegral.integral_add (h a i) (h b j)]
  simp only [intervalIntegral.integral_const_mul,integral_pow,pow_succ,mul_zero,sub_zero]
theorem small_mass (r : Range p) (hw : 0 < w) (hu : w ≤ 1) :
    plane 1 w (fun x z => marg p (z^p) x) ≤ w*baseMass w := by
  have hn := marg_nice r w
  rw [hn.swap,baseMass,ite_eq_left hu]
  have hi : IntegrableOn (fun z => ∫ x in posI 1, marg p (z^p) x) (posI w) := hn.int.integral_prod_right
  refine (seg_le hw.le hi (tri_cont 0.5 (-1.041/2) 0.152 0 2 8) ?h).trans ?_
  rotate_left
  · rw [tri_int]; push_cast
    have he := mul_le_of_le_one_right (pow_nonneg hw.le 8) hu
    nlinarith only [he,pow_nonneg hw.le 8]
  intro z hz; rw [seg_eq zero_le_one]
  have ht := hz.2.le.trans hu
  have hp := Real.rpow_le_rpow_of_exponent_ge hz.1 ht (show ((8:ℕ):ℝ) ≤ p by norm_num; linarith only [r.lo])
  rw [Real.rpow_natCast] at hp
  unfold tri; rw [pow_zero]
  change axis p z ≤ _
  linarith only [(axis_bounds r hz.1 ht).2,hp]
theorem big_mass (r : Range p) (hw : 1 < w) :
    plane 1 w (fun x z => marg p (z^p) x) ≤ w*baseMass w := by
  have hn := marg_nice r w
  have hi : IntegrableOn (fun x => ∫ z in posI w, marg p (z^p) x) (posI 1) := hn.int.integral_prod_left
  have hw0 := zero_lt_one.trans hw
  refine (seg_le zero_le_one hi (tri_cont 1.061 (-0.134/w^8) (0.054/w^8) 2 10 18) ?h).trans ?_
  rotate_left
  · rw [tri_int,baseMass,ite_eq_right hw.not_ge]; push_cast
    field_simp; norm_num; linarith
  intro x hx
  rw [marg_strip r hx.1 (hx.2.trans hw).le]
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (mass_total r).2 (tail_lo r hx hw.le)) (sq_nonneg x)).trans_eq ?_
  unfold tri; ring
theorem mass_base (r : Range p) (hw : 0 < w) :
    plane 1 w (fun x z => marg p (z^p) x) ≤ w*baseMass w := by
  rcases le_or_gt w 1 with hu|hu
  · exact small_mass r hw hu
  · exact big_mass r hu
theorem complement (p : ℝ) (hw : 0 < w) :
    plane 1 w (ordinary p) = w-plane w 1 (ordinary p) := by
  rw [(ord_nice p 1 w).swap]
  have hn : Nice w 1 (fun _ _ => 1) := ⟨measurable_const,fun _ _ _ _ => ⟨zero_le_one,le_rfl⟩⟩
  have hi : plane w 1 (fun _ _ => 1) = w := by
    simp [plane,posI,Real.volume_real_Ioo,hw.le]
  have he := hn.sub (ord_nice p w 1); rw [hi] at he; rw [←he]
  apply setIntegral_congr_fun measurableSet_Ioo; intro z hz
  apply setIntegral_congr_fun measurableSet_Ioo; intro x hx
  have hx0 := hx.1; have hz0 := hz.1
  dsimp [ordinary]; rw [add_comm (z^p)]; field_simp; ring
theorem share_base (r : Range p) (hw : 0 < w) : plane 1 w (ordinary p) ≤ w*baseShare w := by
  unfold baseShare; split
  next hu =>
    rw [complement p hw]
    have hi : IntegrableOn (fun z => ∫ x in posI 1, ordinary p z x) (posI w) := (ord_nice p w 1).int.integral_prod_left
    have hl : (∫ z in (0:ℝ)..w, tri 1.018 (-0.12) 0 1 9 0 z) ≤ plane w 1 (ordinary p) := by
      rw [←seg_eq hw.le]
      refine setIntegral_mono_on ((tri_cont _ _ _ _ _ _).integrableOn_Icc.mono_set Ioo_subset_Icc_self) hi measurableSet_Ioo ?_
      intro z hz
      have h1 := hz.2.le.trans hu
      rw [ordin_strip r hz.1 h1,div_one]
      have ht := (tail_bounds r (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
        (by linarith only [r.lo] : 0 ≤ p-2) hz.1.le).2
      rw [show p-2+1=p-1 by ring,div_eq_mul_one_div] at ht
      have h2 := Real.rpow_le_rpow_of_exponent_ge hz.1 h1 (show ((8:ℕ):ℝ) ≤ p-1 by norm_num; linarith only [r.lo])
      rw [Real.rpow_natCast] at h2
      have h3 : 1/(p-1) ≤ 0.12 := (div_le_iff₀ (by linarith only [r.lo])).mpr (by linarith only [r.lo])
      have h4 := ht.trans (mul_le_mul h2 h3 (one_div_nonneg.mpr (by linarith only [r.lo])) (pow_nonneg hz.1.le _))
      unfold tri; linarith only [mul_le_mul_of_nonneg_left (sub_le_sub (share_total r).1 h4) hz.1.le]
    rw [tri_int] at hl; push_cast at hl
    have he := pow_le_pow_of_le_one hw.le hu (by decide : (8:ℕ) ≤ 10)
    linarith only [he,hl,pow_nonneg hw.le 8]
  next hu =>
    have hi : IntegrableOn (fun x => ∫ z in posI w, ordinary p x z) (posI 1) := (ord_nice p 1 w).int.integral_prod_left
    refine (seg_le zero_le_one hi (tri_cont 1.028 0 0 1 0 0) ?_).trans ?_
    · intro x hx; rw [ordin_strip r hx.1 (hx.2.le.trans (le_of_not_ge hu))]
      have ht : 0 ≤ tail p 1 (p-2) (x/w) := by
        apply intervalIntegral.integral_nonneg (div_nonneg hx.1.le hw.le)
        intro z hz; have hz0 := hz.1; unfold kernel; positivity
      unfold tri; linarith only [mul_le_mul_of_nonneg_left ((sub_le_self _ ht).trans (share_total r).2) hx.1.le]
    · rw [tri_int]; push_cast; field_simp; norm_num
end JointEntropy.PentCredit
