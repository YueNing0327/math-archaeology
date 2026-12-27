import JointEntropy.PentProjectionTariff

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Ramp Real
open scoped Classical
variable {I J : Rows m} {T a c : ℝ} {opp : Bool}
variable {z : Fin m}

def fraction (opp : Bool) (x : ℝ) (z : Fin m) := (m:ℝ)*mask opp z x

theorem fraction_mem [NeZero m] (opp : Bool) (x : ℝ) (z : Fin m) :
    fraction opp x z ∈ Icc (0:ℝ) 1 := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have h : mask opp z x ≤ 1/(m:ℝ) := by
    cases opp
    · exact le_rfl
    · change width z x ≤ 1/(m:ℝ)
      rw [← segment_length z]
      exact measureReal_mono inter_subset_left measure_Ioo_lt_top.ne
  exact ⟨mul_nonneg hm.le (mask_nn _ _ _), (mul_le_mul_of_nonneg_left h hm.le).trans_eq
    (mul_one_div_cancel hm.ne')⟩

theorem fraction_full [NeZero m] (x : ℝ) (z : Fin m) : fraction false x z = 1 :=
  mul_one_div_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m) : (m:ℝ) ≠ 0)

theorem fraction_high [NeZero m] (h : fraction opp x z < 1) (X : Set (Fin m)) : x ≤ rank X z := by
  by_contra! he
  have ht := (rank_edge X z).trans he.le
  unfold edgeTop at ht
  have hw : width z x = 1/(m:ℝ) := by
    rw [width_formula,min_eq_left ht,add_div,add_sub_cancel_left,
      max_eq_left (one_div_nonneg.mpr (Nat.cast_nonneg _))]
  have ho : fraction opp x z = fraction false x z := by cases opp <;> simp [fraction,mask,hw]
  rw [ho,fraction_full] at h
  exact h.false

theorem poor_sub (I : Rows m) : poor I ⊆ deck I := fun _ h => bad_nonempty h

theorem wall_rank (hx : 0 < x) (I : Rows m) (z : Fin m) :
    nlen x (poor I) + gapLen x I z ≤ rank (poor I) z / x := by
  have hs : poor I ⊆ (deck I) := poor_sub I
  have h : (poor I).ncard + (deck I ∩ Ioi z).ncard ≤
      (deck I).ncard + (poor I ∩ Ioi z).ncard := by
    have he : poor I ∩ (deck I ∩ Ioi z) = poor I ∩ Ioi z := by
      rw [← inter_assoc,inter_eq_self_of_subset_left hs]
    have hc := ncard_union_add_ncard_inter (poor I) (deck I ∩ Ioi z)
    rw [he] at hc
    exact hc.ge.trans (Nat.add_le_add_right (ncard_le_ncard (union_subset hs inter_subset_left)) _)
  have hu : ((poor I).ncard:ℝ) + (deck I ∩ Ioi z).ncard ≤
      ((deck I).ncard:ℝ) + (poor I ∩ Ioi z).ncard := by exact_mod_cast h
  have hv := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hu (Nat.cast_nonneg m : (0:ℝ) ≤ m)) hx.le
  unfold gapLen rank nlen frac
  simp only [add_div] at hv ⊢
  linarith only [hv]

def floor (x : ℝ) (I : Rows m) (z : Fin m) : ℝ := if z ∈ poor I then rank (poor I) z/x else 0
def basic (opp : Bool) (x : ℝ) (I : Rows m) (z : Fin m) :=
  nlen x (I z)*core opp (nlen x (deck I)) (nlen x (I z)) (gapLen x I z) + logIncome x (I z)
def relief (x : ℝ) (E : Set (Fin m)) (a c : ℝ) (I : Rows m) (z : Fin m) :=
  if z ∈ poor I then a*nlen x (E \ I z) + c*nlen x (I z \ E) else 0

theorem row_cap (hp : p ∈ Ioc (1:ℝ) 9.411) (_hx : 0 < x) (I : Rows m) (z : Fin m) :
    1.001 * Cross.angle p (stretch x (I z)) ≤ 1 := by
  have hi := stretch_meas x (I z)
  have h := PentTriangle.angle_mul hp hi
  have hb := Site.angle_bound (show 1 < Cross.P by norm_num [Cross.P]) hi
  rw [Real.norm_eq_abs] at hb
  linarith only [h,hb,le_abs_self (Cross.angle Cross.P (stretch x (I z)))]

theorem gap_nn (hx : 0 < x) (I : Rows m) (z : Fin m) : 0 ≤ gapLen x I z :=
  sub_nonneg.mpr (div_le_div_of_nonneg_right (rank_ge _ _) hx.le)

theorem fraction_ext [NeZero m] (opp : Bool) (x : ℝ) (I : Rows m) (z : Fin m) :
    fraction opp x z * outsideAt opp x I z = outsideAt opp x I z := by
  cases opp
  · rw [fraction_full,one_mul]
  · simp [outsideAt,outside]

theorem pay_row [NeZero m] (hp : p ∈ Ioc (1:ℝ) 9.411) (hx : x ∈ Ioc (0:ℝ) 1)
    (hr : Rates p opp (nlen x (deck I)) (nlen x (poor I)) T a c)
    {E : Set (Fin m)} (he : IsLowerSet E) (z : Fin m) :
    1.001*Cross.angle p (stretch x (I z)) + outsideAt opp x I z ≤
      floor x I z + fraction opp x z * (basic opp x I z + relief x E a c I z) := by
  have hm := fraction_mem opp x z
  have hz := gap_nn hx.1 I z
  have hfx := fraction_ext opp x I z
  by_cases hbad : bad (I z)
  · have hs := bad_nonempty hbad
    have hs₁ : 0 < nlen x (I z) := div_pos hs hx.1
    have hb := nlen_pos hx.1 (A := poor I) (i := z) hbad
    obtain ⟨hn,ht⟩ := hr.bad hb _ _ hs₁ hz
    have hw := wall_rank hx.1 I z
    have hh := row_paid hp hx hs he hn hr.early_nn hr.late_nn ht
    have hext : outsideAt opp x I z = outside opp true (nlen x (deck I)) (nlen x (I z)) (gapLen x I z) := by
      simp [outsideAt,hbad,show z ∈ deck I from hs]
    have hlow : 1.001*Cross.angle p (stretch x (I z)) + outsideAt opp x I z ≤
        floor x I z + (basic opp x I z + relief x E a c I z) := by
      rw [floor,relief,ite_eq_left (show z ∈ poor I from hbad),ite_eq_left (show z ∈ poor I from hbad),hext,basic]
      unfold base at hh
      linarith only [hw,hh]
    rcases hm.2.eq_or_lt with hf|hf
    · rw [hf,one_mul]; exact hlow
    have hh₁ : 1 ≤ floor x I z := by
      rw [floor,ite_eq_left (show z ∈ poor I from hbad)]
      exact (one_le_div hx.1).mpr (fraction_high hf _)
    linarith only [mul_le_mul_of_nonneg_left hlow hm.1,hfx,
      mul_le_mul_of_nonneg_left ((row_cap hp hx.1 I z).trans hh₁) (sub_nonneg.mpr hm.2)]
  · have hgood : Cross.angle p (stretch x (I z)) = 0 := by
      have h := good_angle hp.1 hx.1 hbad
      exact (mul_eq_zero.mp h).resolve_left hx.1.ne'
    have hlow : outsideAt opp x I z ≤ basic opp x I z := by
      rw [basic]
      rcases (nlen_nn hx.1 (I z)).eq_or_lt with hs|hs
      · have hem : I z = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
          exact (nlen_pos hx.1 hi).ne hs
        have hg : z ∉ deck I := by simp [hem,Quart.deck,frac]
        rw [outsideAt,ite_eq_right hg,← hs,zero_mul,hem]
        simp [logIncome]
      · have hz₀ : z ∈ deck I := (div_pos_iff_of_pos_right hx.1).mp hs
        simp only [outsideAt,ite_eq_left hz₀,decide_eq_false hbad]
        exact (hr.good _ _ hs hz).trans (le_add_of_nonneg_right (logIncome_nn hx.1
          (show nz (I z) from (div_pos_iff_of_pos_right hx.1).mp hs)))
    rw [hgood,mul_zero,zero_add,floor,relief,ite_eq_right (show z ∉ poor I from hbad),
      ite_eq_right (show z ∉ poor I from hbad),add_zero,zero_add,← hfx]
    exact mul_le_mul_of_nonneg_left hlow hm.1

end JointEntropy.Grid.PentProjection
