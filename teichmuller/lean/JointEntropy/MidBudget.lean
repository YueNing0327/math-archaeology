import JointEntropy.IntervalShort
import JointEntropy.IntervalTall
import JointEntropy.IntervalCover
import JointEntropy.MidRange

/-! From a binary certificate to the two continuous scalar comparisons,
including both infinite tails. These prices are not the face inequality. -/
namespace JointEntropy
open Cert MidTall Set

def MidShortBudget (M loss p z b : ℝ) : Prop :=
  0 < 1-midShortH p z ∧
  max 0 (demand (1+M) (1-midShortH p z) (midShortD p z*b) -
    (1-midShortH p z)*cap (rate 0.173) b) ≤ midShortS p z-midShortJ p z M loss

def MidTallBudget (F p z b : ℝ) : Prop :=
  0 < a F p z ∧ 0 < N F p z ∧ 0.81*h₂ p z < 0.65*L F p z ∧
  (let J := if b ≤ 1/4 then N F p z else L F p z
   max 0 (demand F (a F p z) (D p z*b) - J*cap (rate 0.173) b) ≤ s p z)

def MidBudget (M loss p : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → ∀ b ∈ Ioc (0:ℝ) 1,
    (z ≤ 2.05 → MidShortBudget M loss p z b) ∧
    (2.05 ≤ z → MidTallBudget (1+M) p z b)

variable {p z b F M loss : ℝ}

theorem mid_short_full_tail (hp : p ∈ Icc (5:ℝ) 6.21) (hz : z ∈ Ioc (0:ℝ) (1/2))
    (hM : M = 0.377 ∧ loss = 1.45 ∨ M = 0.431 ∧ loss = 1.38)
    (hb : b ∈ Ioc (0:ℝ) 1) : MidShortBudget M loss p z b := by
  obtain ⟨hZ, _, ha, _⟩ := mid_short_coefficients hp hz hM
  refine ⟨(div_pos hZ.1 (by norm_num : (0:ℝ) < 13)).trans ha, ?_⟩
  rw [cap, price, mid_caps.2.2.2.2.2.1]
  exact mid_short_tail hp hz hM hb

theorem mid_tall_full_tail (hp : p ∈ Icc (5:ℝ) 6.21) (hz : 32 ≤ z)
    (hF : F ∈ Icc (1:ℝ) 1.431) (hpair : F ≤ 1.377 ∨ 6 ≤ p)
    (hb : b ∈ Ioc (0:ℝ) 1) : MidTallBudget F p z b := by
  obtain ⟨hh, hh₂, ha, hn, _⟩ := mid_tall_coefficients hp hz hF hpair
  have hL : L F p z ≤ 1 :=
    sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans hF.1)) hh)
  have hNL : N F p z ≤ L F p z := sub_le_self _ (mul_nonneg (by norm_num) hh₂)
  refine ⟨lt_trans (by norm_num) ha, lt_trans (by norm_num) hn, ?_, ?_⟩
  · unfold N at hn
    linarith only [hn, hL]
  have hc : 0 ≤ cap (rate 0.173) b := by
    rw [cap, price, mid_caps.2.2.2.2.2.1]
    exact le_min (mul_nonneg (by have := Real.log_two_gt_d9; positivity)
      (sub_nonneg.mpr hb.2)) (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
        (Real.log_nonpos hb.1.le hb.2))
  have he := mid_tall_tail hp hz hF hpair hb
  rw [← mid_caps.2.2.2.2.2.1] at he
  have hJ : N F p z ≤ if b ≤ 1/4 then N F p z else L F p z := by
    split
    · exact le_rfl
    · exact hNL
  exact le_trans (max_le_max le_rfl
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hJ hc) _)) he

theorem mid_budget_of_cover {m e f P : I}
    (hm : m.Holds M) (he : e.Holds loss) (hf : f.Holds (1+M)) (hp' : P.Holds p)
    (hp : p ∈ Icc (5:ℝ) 6.21)
    (hM : M = 0.377 ∧ loss = 1.45 ∨ M = 0.431 ∧ loss = 1.38)
    (hpair : 1+M ≤ 1.377 ∨ 6 ≤ p)
    (hs : Covered (short m e) (bounds 500 2050) P)
    (ht : ∀ j : Fin 30, Covered (tall f) (dyadic j.val) P) :
    MidBudget M loss p := by
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp.1
  have hF : 1+M ∈ Icc (1:ℝ) 1.431 := by
    rcases hM with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  intro z hz b hb
  constructor
  · intro h
    rcases le_total z (1/2) with hl|hl
    · exact mid_short_full_tail hp ⟨hz, hl⟩ hM hb
    have hmz : (bounds 500 2050).Holds z := by
      apply bounds_holds
      constructor <;> norm_num <;> linarith only [hl, h]
    obtain ⟨_,_,_,hx,hy,hc⟩ := hs.sound hmz hp'
    exact short_sound hm he hx hy hM hz hp1 hb hc
  · intro h
    rcases le_total 32 z with hl|hl
    · exact mid_tall_full_tail hp hl hF hpair hb
    obtain ⟨j, hj⟩ := mid_dyadic_cover hp ⟨h,hl⟩
    obtain ⟨_,_,_,hx,hy,hc⟩ := (ht j).sound (dyadic_holds hj) hp'
    exact tall_sound hf hx hy hF.1 h hp1 hb hc

end JointEntropy

