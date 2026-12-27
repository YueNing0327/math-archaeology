import JointEntropy.CellsSept
import JointEntropy.SeptCheckShort
import JointEntropy.SeptSmallTail
import JointEntropy.SeptKneeRow
import JointEntropy.SeptSmallChord

open Set
namespace JointEntropy.Sept
variable {p z b l v : ℝ}

theorem small_budget (hp : p ∈ Icc (7.140:ℝ) 7.141)
    (hz : z ∈ Ioc (0:ℝ) 2.65) (hb : b ∈ Ioc (0:ℝ) 1) : Small p z b := by
  rcases le_total z (1/2) with hl|hl
  · exact short_tail hp ⟨hz.1,hl⟩ hb
  have hpp : (Cert.bounds 7140 7141).Holds p := by
    apply Cert.bounds_holds
    constructor <;> norm_num <;> linarith only [hp.1,hp.2]
  have hmz : (Cert.bounds 500 2650).Holds z := by
    apply Cert.bounds_holds
    constructor <;> norm_num <;> linarith only [hl,hz.2]
  obtain ⟨_,_,_,hx,hy,hc⟩ := Check.short_checked.sound hmz hpp
  exact Check.short_sound hx hy hz.1 (by linarith only [hp.1]) hb hc

theorem row_paid (hp : p ∈ Icc (7.140:ℝ) 7.141) (hz : z ∈ Ioc (0:ℝ) 2.65)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : 0 < l) (hv : v ∈ Icc (0:ℝ) (l/2)) :
    0 ≤ D p z*b + rowCost p z b l v := by
  have hp' : 1 < p := by linarith only [hp.1]
  obtain ⟨ha,h₁,h₂⟩ := small_budget hp hz hb
  have hr : knee ∈ Ioc (0:ℝ) (1/2) := by
    have ht := Real.log_two_gt_d9
    unfold knee A₀
    exact ⟨one_div_pos.mpr (by linarith only [ht]),
      one_div_le_one_div_of_le (by norm_num) (by linarith only [ht])⟩
  have hd : 0 ≤ D p z := by have := hz.1; unfold D; positivity
  exact small_chord hp' hz.1 ha hd hb.1 hl hv
    (knee_row hp' hz.1 ha hd hb hl hr h₁ (min_le_left _ _))
    (knee_row hp' hz.1 ha hd hb hl (by norm_num) h₂ ((min_le_right _ _).trans_eq (by ring)))

end JointEntropy.Sept
