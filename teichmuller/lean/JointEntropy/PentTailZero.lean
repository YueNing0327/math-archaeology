import JointEntropy.PentTailRates

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
variable {v e s u : ℝ}

def ZeroLate (p : ℝ) : Prop := ∀ L t v : ℝ, L ∈ Ioc (0:ℝ) 1 → t ∈ Ioc (0:ℝ) 1 → v ∈ Icc (0:ℝ) t →
  (∀ u ∈ Icc (tau L*L) L, remainder p t v (2*√(1/L)) 0 ≤ L-tau L*L + u + v*rootPrice L u) ∧
  (L = 1 → ∀ u ∈ Icc (0.08:ℝ) 1, remainder p t v 2 0 ≤ 1-0.08+u+v*logPrice 1 u) ∧
  (0.73 ≤ L → ∀ u ∈ Icc (0.0292:ℝ) 0.73,
    remainder p t v (2*√(1/L)) 0 ≤ L-0.0292+u+v*logPrice 0.73 u)

theorem root_id (hL : L ∈ Ioc (0:ℝ) 1) : 2-log L+lift 1 L = 2*√(1/L) := by
  rw [lift_short hL.1 hL.2];ring

theorem tau_mem (L : ℝ) : tau L ∈ Ioc (0:ℝ) 0.08 := by unfold tau; split_ifs <;> norm_num

theorem small_late (hz : ZeroLate p) (o : Bool) (hL : L ∈ Ioc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) L)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e) :
    deficit p t e v-Qbase L (t+e) ≤ b+(v+e)*lateRate o L b := by
  have h₁ := hL.1
  rw [margin_eq h₁ (add_pos_of_pos_of_nonneg ht.1 he) he,root_id hL]
  have ha := hz L t v hL ht hv
  unfold lateRate splitAt
  by_cases h : o ∨ L ≤ 0.73
  · simp only [ite_eq_left h]
    let T := tau L*L
    have hT : T ∈ Ioc (0:ℝ) 0.08 := ⟨mul_pos (tau_mem L).1 h₁,
      (mul_le_of_le_one_right (tau_mem L).1.le hL.2).trans (tau_mem L).2⟩
    let w := min L (b+T)
    have hw : w ∈ Icc T L := ⟨le_min (mul_le_of_le_one_left h₁.le (by linarith only [(tau_mem L).2]))
      (le_add_of_nonneg_left hb.1),min_le_left _ _⟩
    have hu := hT.1.trans_le hw.1
    have hval : 0.6*(lift 1 w-lift 1 L+log (L/w)) = rootPrice L w := by
      rw [lift_short hu (hw.2.trans hL.2),lift_short h₁ hL.2,log_div h₁.ne' hu.ne',rootPrice];ring
    have hh := tail_root ht.1 hv he hL.2 hT hw ha.1
    change _ ≤ b + (v+e)*(0.6*(lift 1 w-lift 1 L+log (L/w)))
    rw [hval]
    linarith only [hh,show w ≤ b+tau L*L from min_le_right _ _]
  simp only [ite_eq_right h]
  have hl : 0.73 ≤ L := le_of_not_ge (fun he => h (.inr he))
  have hD : 2 ≤ 2*√(1/L) := by linarith only [Real.one_le_sqrt.mpr ((one_le_div h₁).mpr hL.2)]
  have hu : min 0.73 (b+0.0292) ∈ Icc (0.0292:ℝ) 0.73 :=
    ⟨le_min (by norm_num) (le_add_of_nonneg_left hb.1),min_le_left _ _⟩
  have hh := tail_log ht.1 hv he hD le_rfl (by norm_num : (0.0292:ℝ) ∈ Ioc (0:ℝ) 0.08) hu (ha.2.2 hl)
  unfold logPrice at hh
  linarith only [hh,min_le_right (0.73:ℝ) (b+0.0292)]

theorem big_late (hz : ZeroLate p) (o : Bool) (hl : 1 ≤ L) (hb : 0 ≤ b)
    (ht : t ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) t) (he : 0 ≤ e) :
    deficit p t e v-Qbase L (t+e) ≤ b+(v+e)*lateRate o L b := by
  have hs := add_pos_of_pos_of_nonneg ht.1 he
  have hL := zero_lt_one.trans_le hl
  have hl₀ {y : ℝ} (hy : 1 ≤ y) : lift 1 y = 0 := by
    rw [lift,max_eq_left (sqrt_le_one.mpr ((div_le_one (zero_lt_one.trans_le hy)).mpr hy))];simp [ξ]
  have hc : 0 ≤ lateRate o L b := by
    cases o
    · simp only [lateRate,Bool.false_eq_true,false_or,ite_eq_right (by linarith : ¬ L ≤ 0.73),splitAt]
      exact mul_nonneg (by norm_num) (log_nonneg ((one_le_div (lt_min (by norm_num) (by linarith))).mpr (min_le_left _ _)))
    simp only [lateRate,splitAt,true_or,ite_true,hl₀ hl]
    have hm := lt_min hL (add_pos_of_nonneg_of_pos hb (mul_pos (tau_mem L).1 hL))
    exact mul_nonneg (by norm_num) (add_nonneg (by simpa using lift_nn (min L (b+tau L*L)))
      (log_nonneg ((one_le_div hm).mpr (min_le_left _ _))))
  have he₀ : ∀ z ∈ Icc (0:ℝ) (1-t), deficit p t z v-Qbase 1 (t+z) ≤ b+(v+z)*lateRate o L b := by
    intro z h
    cases o
    · have h₁ := small_late hz false (right_mem_Ioc.mpr zero_lt_one) (show min b 1 ∈ Icc (0:ℝ) 1 from
        ⟨le_min hb zero_le_one,min_le_right _ _⟩) ht hv h.1
      have hu : min 0.73 (min b 1+0.0292) = min 0.73 (b+0.0292) := by
        rcases le_total b 1 with e|e
        · rw [min_eq_left e]
        rw [min_eq_right e,min_eq_left (by norm_num : (0.73:ℝ) ≤ 1+0.0292),min_eq_left (by linarith)]
      simp only [lateRate,splitAt,Bool.false_eq_true,false_or,ite_eq_right (by linarith : ¬ L ≤ 0.73),
        ite_eq_right (by norm_num : ¬ (1:ℝ) ≤ 0.73),hu] at h₁ ⊢

      exact h₁.trans (add_le_add (min_le_left _ _) le_rfl)
    · have hf := (hz 1 t v (by norm_num) ht hv).2.1 rfl
      let u := min 1 (b+0.08)
      have hu : u ∈ Icc (0.08:ℝ) 1 := ⟨le_min (by norm_num) (le_add_of_nonneg_left hb),min_le_left _ _⟩
      have ha := tail_log ht.1 hv h.1 (le_refl 2) (by norm_num : (0.73:ℝ) ≤ 1)
        (by norm_num : (0.08:ℝ) ∈ Ioc (0:ℝ) 0.08) hu hf
      have htau : tau L = 0.08 := by unfold tau;split_ifs <;> linarith
      have hval : logPrice 1 u ≤ lateRate true L b := by
        simp only [lateRate,splitAt,true_or,ite_true,htau,hl₀ hl,sub_zero,logPrice]
        have hup : 0 < u := by linarith only [hu.1]
        have hm : 0 < min L (b+0.08*L) := lt_min hL (by linarith)
        have hx : 1/u ≤ L/min L (b+0.08*L) := by
          rw [div_le_div_iff₀ hup hm,one_mul]
          unfold u; rw [mul_min_of_nonneg _ _ hL.le,mul_one]
          exact min_le_min le_rfl (by linarith only [mul_le_mul_of_nonneg_right hl hb])
        exact mul_le_mul_of_nonneg_left ((log_le_log (by positivity) hx).trans
          (le_add_of_nonneg_left (lift_nn _))) (by norm_num)
      rw [margin_eq zero_lt_one (add_pos_of_pos_of_nonneg ht.1 h.1) h.1,log_one,hl₀ le_rfl,sub_zero,add_zero]
      linarith only [ha,show u ≤ b+0.08 from min_le_right _ _,
        mul_le_mul_of_nonneg_left hval (add_nonneg hv.1 h.1)]
  rcases le_total (t+e) 1 with h|h
  · have hq : Qbase 1 (t+e) ≤ Qbase L (t+e) := by
      rw [Qbase,Qbase,hl₀ hl,hl₀ le_rfl,div_one,log_div hs.ne' hL.ne']
      linarith only [log_le_sub_one_of_pos hL,mul_le_mul_of_nonneg_right h (log_nonneg hl)]
    exact (sub_le_sub_left hq _).trans (he₀ e ⟨he,by linarith⟩)
  have hh := he₀ (1-t) ⟨sub_nonneg.mpr ht.2,le_rfl⟩
  rw [add_sub_cancel,show Qbase 1 1 = 0 by simp [Qbase,hl₀ le_rfl]] at hh
  have hle : 1-t ≤ e := by linarith
  have h₁ := deficit_mono (p := p) (Ioc_subset_Icc_self ht) hv (sub_nonneg.mpr ht.2) hle (by linarith)
  linarith only [hh,h₁,Qbase_nn hL hs,mul_le_mul_of_nonneg_right hle hc]

end JointEntropy.Grid.PentProjection
