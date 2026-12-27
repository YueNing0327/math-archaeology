import JointEntropy.CellsNine
import JointEntropy.NineCheckShort
import JointEntropy.NineCheckTall
import JointEntropy.NineShortTail
import JointEntropy.NineTallTail
import JointEntropy.NineKneeRow
import JointEntropy.NineChord

/-! Actual continuous budget for every positive height. No covering
predicate is left as a hypothesis. -/
open Set
namespace JointEntropy.Nine
variable {p z b l v : ℝ}

private theorem adjacent (x : ℝ) (k : ℕ) (hx : 1 ≤ x) (hk : x ≤ 2^(k+1)) :
    ∃ j : ℕ, j < k+1 ∧ x ∈ Icc (2^j) (2^(j+1)) := by
  induction k with
  | zero => exact ⟨0,by decide,by simpa only [pow_zero] using hx,hk⟩
  | succ k ih =>
    rcases le_total x (2^(k+1)) with h | h
    · obtain ⟨j,hj,hs⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, hs⟩
    · exact ⟨k+1,by omega,h,hk⟩

theorem budget (hp : p ∈ Icc (6.409:ℝ) 6.410) : Budget p := by
  have hp' : 1 < p := by linarith only [hp.1]
  have hpp : (Cert.bounds 6409 6410).Holds p := by
    apply Cert.bounds_holds
    constructor <;> norm_num <;> linarith only [hp.1,hp.2]
  intro z hz b hb
  constructor
  · intro h
    rcases le_total z (1/2) with hl|hl
    · exact short_tail hp ⟨hz,hl⟩ hb
    have hmz : (Cert.bounds 500 2300).Holds z := by
      apply Cert.bounds_holds
      constructor <;> norm_num <;> linarith only [hl,h]
    obtain ⟨_,_,_,hx,hy,hc⟩ := Check.short_checked.sound hmz hpp
    exact Check.short_sound hx hy hz hp' hb hc
  · intro h
    rcases le_total 64 z with hu|hu
    · exact tall_tail hp hu hb
    obtain ⟨h₁,h₂⟩ := tall_x_range hp ⟨h,hu⟩
    obtain ⟨j,hj,hl,hr⟩ := adjacent (Tall.x p z*1048576) 35
      (by linarith only [h₁]) (by norm_num; linarith only [h₂])
    let i : Fin 36 := ⟨j,hj⟩
    have hm : (Check.dyadic9 i.val).Holds (Tall.x p z) :=
      Check.holds9 ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<1048576)).mpr hl,
        (le_div_iff₀ (by norm_num : (0:ℝ)<1048576)).mpr hr⟩
    obtain ⟨_,_,_,hx,hy,hc⟩ := (Check.tall_checked i).sound hm hpp
    exact Check.tall_sound hx hy h hp' hb hc

theorem row_paid (hp : p ∈ Icc (6.409:ℝ) 6.410) (hz : z ∈ Ioc (0:ℝ) 2.3)
    (hb : b ∈ Ioc (0:ℝ) 1) (hl : 0 < l) (hv : v ∈ Icc (0:ℝ) (l/2)) :
    0 ≤ D p z*b + rowCost p z b l v := by
  have hp' : 1 < p := by linarith only [hp.1]
  obtain ⟨ha,h₁,h₂⟩ := (budget hp z hz.1 b hb).1 hz.2
  have hr : rho ∈ Ioc (0:ℝ) (1/2) := by
    have ht := Real.log_two_gt_d9
    have hh : 0 < 12*Real.log 2 := by linarith only [ht]
    exact ⟨one_div_pos.mpr hh, one_div_le_one_div_of_le (by norm_num) (by linarith only [ht])⟩
  have hd := (physical_signs hp' hz.1).2.2
  exact small_chord hp' hz.1 ha hd hb.1 hl hv
    (knee_row hp' hz.1 ha hd hb hl hr h₁)
    (knee_row hp' hz.1 ha hd hb hl (by norm_num) h₂)

end JointEntropy.Nine
