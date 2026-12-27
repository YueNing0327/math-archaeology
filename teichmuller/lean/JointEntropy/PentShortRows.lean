import JointEntropy.PentBadLong
import JointEntropy.PentCreditActual

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

variable {r L b t : ℝ}
/-- Only a scalar comparison, independent of any geometry, remains. -/
def ShortRows (p : ℝ) : Prop := ∀ (opp : Bool) (L b t v e : ℝ), 0 < L → b ∈ Ioc (0:ℝ) L →
  t ∈ Icc (0:ℝ) 1 → v ∈ Icc (0:ℝ) t → 0 ≤ e → 0 < t+e → t+e ≤ 2*L →
  deficit p t e v ≤ b + Qbase L (t+e) + min ((1-t)*earlyRate opp L b) ((v+e)*lateRate opp L b)

theorem bad_of_short (hp : p ∈ Ioc (1:ℝ) 9.411) (hr : ShortRows p) : BadRows p := by
  intro o L b s h hL hb hs hh
  have h₀ : 0 ≤ earlyRate o L b ∧ 0 ≤ lateRate o L b := by
    cases o
    · exact ⟨(adjacent_rates hp L b hL (Ioc_subset_Icc_self hb)).1,
        (adjacent_rates hp L b hL (Ioc_subset_Icc_self hb)).2.1⟩
    exact ⟨(opposite_rates hp L b hL (Ioc_subset_Icc_self hb)).1,
      (opposite_rates hp L b hL (Ioc_subset_Icc_self hb)).2.1⟩
  rcases le_total s (2*L) with hst|hst
  · have he := base_short (b := b) o hL hs hh hst
    refine ⟨(add_nonneg hb.1.le (Qbase_nn hL hs)).trans he,?_⟩
    intro t e v ht h₁ h₂ hv
    subst s
    have h₃ := hr o L b t v e hL hb ht hv h₁ hs hst
    unfold deficit at h₃
    linarith only [he,h₃]
  have hf := long_floor (b := b) o hL hs hh hst
  refine ⟨(add_nonneg hb.1.le (mul_nonneg hs.le (add_nonneg (by norm_num) (lift_nn _)))).trans hf,?_⟩
  intro t e v ht h₁ h₂ hv
  subst s
  have h₃ := long_deficit hp ht hv h₁ hs
  unfold deficit at h₃
  have hx := le_min (mul_nonneg (sub_nonneg.mpr ht.2) h₀.1) (mul_nonneg (add_nonneg hv.1 h₁) h₀.2)
  linarith only [hf,h₃,hx,hb.1]

end JointEntropy.Grid.PentProjection

namespace Teichmuller
open JointEntropy Grid PentProjection

theorem five_of_short_rows (hr : ShortRows (R 5)) : BoxWins 5 (R 5) :=
  five_of_bad_rows PentCredit.actual_five (bad_of_short ⟨by linarith only [five_lower],five_upper.le⟩ hr)

theorem all_of_short_rows (hr : ShortRows (R 5)) : AllDimensions :=
  all_iff_five.mpr (five_of_short_rows hr)

end Teichmuller
