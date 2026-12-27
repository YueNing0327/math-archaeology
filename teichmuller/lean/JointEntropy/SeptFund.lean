import JointEntropy.CellsSeptTall
import JointEntropy.SeptCheckTall

/-! All shared boundaries are included. The choice of scale is
made on the whole interval, not at sampled exponents. -/
open Set
namespace JointEntropy.Sept
open Cert
variable {p z b : ℝ}

private theorem funded_cell {l r : ℤ} (hp : p ∈ Icc (7.140:ℝ) 7.141)
    (hz : z ∈ Icc (2.65:ℝ) 20) (hb : 0 < b)
    (hc : Covered (Check.tall (q l) (q r)) (bounds 2650 20000) (bounds 7140 7141))
    (hl : 0 ≤ (l:ℝ)/1000) (hr : (r:ℝ)/1000 ≤ 1)
    (h : b ∈ Icc ((l:ℝ)/1000) ((r:ℝ)/1000)) : Funded p z b := by
  have hz' : (bounds 2650 20000).Holds z := by
    apply bounds_holds
    constructor <;> norm_num <;> linarith only [hz.1,hz.2]
  have hp' : (bounds 7140 7141).Holds p := by
    apply bounds_holds
    constructor <;> norm_num <;> linarith only [hp.1,hp.2]
  obtain ⟨_,_,_,hx,hy,he⟩ := hc.sound hz' hp'
  exact Check.tall_sound (holds_q l) (holds_q r) hx hy hl hr h hb
    (by linarith only [hz.1]) (by linarith only [hp.1]) he

set_option maxHeartbeats 800000 in
theorem funded (hp : p ∈ Icc (7.140:ℝ) 7.141) (hz : z ∈ Icc (2.65:ℝ) 20)
    (hb : b ∈ Ioc (0:ℝ) 1) : Funded p z b := by
  have h₀ := hb.1.le
  rcases le_total b (300/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_0_300 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (500/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_300_500 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (600/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_500_600 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (700/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_600_700 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (750/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_700_750 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (800/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_750_800 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (850/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_800_850 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (875/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_850_875 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (900/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_875_900 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (925/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_900_925 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (950/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_925_950 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (975/1000) with hu|h₀
  · refine funded_cell hp hz hb.1 Check.covered_950_975 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  have hu := hb.2
  refine funded_cell hp hz hb.1 Check.covered_975_1000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]

end JointEntropy.Sept
