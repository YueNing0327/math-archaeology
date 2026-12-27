import JointEntropy.PentPlaneCash
import JointEntropy.PentExterior
import JointEntropy.PentWallRates
import JointEntropy.PentCombine
import JointEntropy.PentNormalLower

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

def TariffTest (p : ℝ) (opp : Bool) := ∀ L b : ℝ, 0 < L → b ∈ Icc (0:ℝ) L →
  Rates p opp L b (splitAt opp L) (earlyRate opp L b) (lateRate opp L b)

theorem split_pos (opp : Bool) {L : ℝ} (hL : 0 < L) : 0 < splitAt opp L := by
  unfold splitAt tau; split_ifs <;> positivity

theorem plane_of_tariff (hp : p ∈ Icc (2:ℝ) 9.411) (hs : TariffTest p opp) : PlaneTest p opp := by
  intro n hn u P Q hu hf
  have he : ExternalTest p opp := by
    cases opp
    · exact PentExterior.external_adjacent hp
    exact external_opposite p
  have h₀ := he P Q hu hf
  have hm : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hu₀ := hu.1
  have hp₁ : p ∈ Ioc (1:ℝ) 9.411 := ⟨by linarith only [hp.1],hp.2⟩
  by_cases hz : (deck P).Nonempty
  case neg =>
    have hd := not_nonempty_iff_eq_empty.mp hz
    have hem (z) : P z = ∅ := by
      refine not_nonempty_iff_eq_empty.mp fun ⟨i,hi⟩ => hz ⟨z,?_⟩
      simpa [deck,nlen] using nlen_pos zero_lt_one hi
    have hj (y) : Q y = ∅ := Set.eq_empty_of_subset_empty (hd ▸ column_sub hf y)
    have hw : poor P = ∅ := Set.eq_empty_of_subset_empty (hd ▸ poor_sub P)
    have hempty : Site.scaled p (∅ : Set (Fin n)) u = 0 := by
      simp [Site.scaled,Cross.angle,dilation,strip,tailLen,ω]
    simp [outsideAt,hd,hj,nlen,frac] at h₀
    simpa [angles,hem,hempty,hw,rank_formula] using h₀
  let L := nlen u (deck P)
  let b := nlen u (poor P)
  have hL : 0 < L := nlen_pos hu.1 hz.choose_spec
  obtain ⟨T,a,c,hT,hr⟩ : ∃ T a c, 0 < T ∧ Rates p opp L b T a c :=
    ⟨_,_,_,split_pos opp hL,hs L b hL ⟨nlen_nn hu.1 _,nlen_mono hu.1 (poor_sub P)⟩⟩
  have hcol := Finset.sum_le_sum (s := Finset.univ) fun y _ => column_grant hu₀ hf hT hr y
  rw [Finset.sum_comm] at hcol
  simp_rw [grant_row] at hcol
  have hrow := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
    pay_row hp₁ hu hr (early_lower (T := T) hu₀ hf) z
  simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum] at hrow
  have hh := sum_cash hu₀ hf p opp
  have hfl := floor_sum hu₀ P
  change 1.001*(1/(n:ℝ)*angles p u P) + _ ≤ B (poor P) 1 + 1/(n:ℝ)*receipts opp u P Q
  have hangle : angles p u P = u * ∑ z, Cross.angle p (stretch u (P z)) := by
    simp [angles,Site.scaled,stretch,Finset.mul_sum]
  rw [hangle,← hh,← hfl]
  have hpos : 0 ≤ u * (1/(n:ℝ)) := by positivity
  linarith only [h₀,mul_le_mul_of_nonneg_left hrow hpos,mul_le_mul_of_nonneg_left hcol hpos]

end JointEntropy.Grid.PentProjection

namespace Teichmuller
open JointEntropy Grid PentProjection

theorem all_of_tariffs (hreal : PentCredit.RealRows (R 5))
    (hs : ∀ opp, TariffTest (R 5) opp) : AllDimensions :=
  all_of_plane hreal (plane_of_tariff ⟨by linarith only [five_lower],five_upper.le⟩ (hs true))
    (plane_of_tariff ⟨by linarith only [five_lower],five_upper.le⟩ (hs false))

end Teichmuller
