import JointEntropy.PentAdjacentRates
import JointEntropy.PentPlaneTotal

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} [NeZero m] {p x T a c : ℝ} {I J : Rows m} {opp : Bool}

/-- The unresolved scalar inequality for a row with holes. -/
def BadRows (p : ℝ) : Prop := ∀ (opp : Bool) (L b s h : ℝ), 0 < L → b ∈ Ioc (0:ℝ) L →
  0 < s → 0 ≤ h → 0 ≤ base opp L b s h ∧
    RowTest p s (base opp L b s h) (earlyRate opp L b) (lateRate opp L b)

theorem tariffs_of_bad (hp : p ∈ Ioc (1:ℝ) 9.411) (hbad : BadRows p) (opp : Bool) :
    TariffTest p opp := by
  intro L b hL hb
  have hg := fun s h hs hh => well_paid opp hL (s := s) (h := h) hs hh
  have h₀ := fun h₁ s h => hbad opp L b s h hL ⟨h₁,hb.2⟩
  cases opp
  · obtain ⟨ha,hc,hl,he,ht⟩ := adjacent_rates hp L b hL hb
    exact ⟨ha,hc,hl,he,ht,hg,h₀⟩
  · obtain ⟨ha,hc,hl,he,ht⟩ := opposite_rates hp L b hL hb
    exact ⟨ha,hc,hl,he,ht,hg,h₀⟩

end JointEntropy.Grid.PentProjection

namespace Teichmuller
open JointEntropy Grid PentProjection

theorem five_of_bad_rows (hreal : PentCredit.RealRows (R 5)) (hbad : BadRows (R 5)) :
    BoxWins 5 (R 5) := by
  have hp : R 5 ∈ Icc (2:ℝ) 9.411 := ⟨by linarith only [five_lower],five_upper.le⟩
  have ht := tariffs_of_bad ⟨by linarith only [hp.1],hp.2⟩ hbad
  exact five_of_plane hreal (plane_of_tariff hp (ht true)) (plane_of_tariff hp (ht false))

theorem all_of_bad_rows (hreal : PentCredit.RealRows (R 5)) (hbad : BadRows (R 5)) :
    AllDimensions := all_iff_five.mpr (five_of_bad_rows hreal hbad)

end Teichmuller
