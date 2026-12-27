import JointEntropy.CellsHexHigh
import JointEntropy.HexCheckHigh

/-! All shared boundaries are included. The choice of scale is
made on the whole interval, not at sampled exponents. -/
open Set
namespace JointEntropy.Hex
open Cert
variable {p z b : ℝ}

private def knot (n : ℤ) : I := ⟨n*10^38,n*10^38,true⟩

private theorem hknot (n : ℤ) : (knot n).Holds ((n:ℝ)/10000) := by
  intro _
  norm_num [knot,v,Cert.S]
  constructor <;> exact le_of_eq (by ring)

private theorem funded_cell {l r : ℤ} (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hz : z ∈ Icc (2.78:ℝ) 20) (hb : 0 < b)
    (hc : Covered (Check.highTest (knot l) (knot r)) (bounds 2780 20000) Check.exponents)
    (hl : 0 ≤ (l:ℝ)/10000) (hr : (r:ℝ)/10000 ≤ 1)
    (h : b ∈ Icc ((l:ℝ)/10000) ((r:ℝ)/10000)) : Large p z b := by
  have hz' : (bounds 2780 20000).Holds z := by
    apply bounds_holds
    constructor <;> norm_num <;> linarith only [hz.1,hz.2]
  have hp' : Check.exponents.Holds p := by
    intro _
    norm_num [Check.exponents,v,Cert.S]
    constructor <;> linarith only [hp.1,hp.2]
  obtain ⟨_,_,_,hx,hy,he⟩ := hc.sound hz' hp'
  exact Check.high_sound (hknot l) (hknot r) hx hy hl hr h hb hz.1 hp he

set_option maxHeartbeats 1600000 in
theorem bounded_high (hp : p ∈ Icc (7.91633:ℝ) 7.916331) (hz : z ∈ Icc (2.78:ℝ) 20)
    (hb : b ∈ Ioc (0:ℝ) 1) : Large p z b := by
  have h₀ := hb.1.le
  rcases le_total b (125/10000) with hu|h₀
  · refine funded_cell (l := 0) (r := 125) hp hz hb.1 Check.high_0_125 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (250/10000) with hu|h₀
  · refine funded_cell (l := 125) (r := 250) hp hz hb.1 Check.high_125_250 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (375/10000) with hu|h₀
  · refine funded_cell (l := 250) (r := 375) hp hz hb.1 Check.high_250_375 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (500/10000) with hu|h₀
  · refine funded_cell (l := 375) (r := 500) hp hz hb.1 Check.high_375_500 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (625/10000) with hu|h₀
  · refine funded_cell (l := 500) (r := 625) hp hz hb.1 Check.high_500_625 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (750/10000) with hu|h₀
  · refine funded_cell (l := 625) (r := 750) hp hz hb.1 Check.high_625_750 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (1000/10000) with hu|h₀
  · refine funded_cell (l := 750) (r := 1000) hp hz hb.1 Check.high_750_1000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (1250/10000) with hu|h₀
  · refine funded_cell (l := 1000) (r := 1250) hp hz hb.1 Check.high_1000_1250 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (1500/10000) with hu|h₀
  · refine funded_cell (l := 1250) (r := 1500) hp hz hb.1 Check.high_1250_1500 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (2000/10000) with hu|h₀
  · refine funded_cell (l := 1500) (r := 2000) hp hz hb.1 Check.high_1500_2000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (3000/10000) with hu|h₀
  · refine funded_cell (l := 2000) (r := 3000) hp hz hb.1 Check.high_2000_3000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (4000/10000) with hu|h₀
  · refine funded_cell (l := 3000) (r := 4000) hp hz hb.1 Check.high_3000_4000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (5000/10000) with hu|h₀
  · refine funded_cell (l := 4000) (r := 5000) hp hz hb.1 Check.high_4000_5000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (6000/10000) with hu|h₀
  · refine funded_cell (l := 5000) (r := 6000) hp hz hb.1 Check.high_5000_6000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (7000/10000) with hu|h₀
  · refine funded_cell (l := 6000) (r := 7000) hp hz hb.1 Check.high_6000_7000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (7500/10000) with hu|h₀
  · refine funded_cell (l := 7000) (r := 7500) hp hz hb.1 Check.high_7000_7500 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (8000/10000) with hu|h₀
  · refine funded_cell (l := 7500) (r := 8000) hp hz hb.1 Check.high_7500_8000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (8250/10000) with hu|h₀
  · refine funded_cell (l := 8000) (r := 8250) hp hz hb.1 Check.high_8000_8250 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (8500/10000) with hu|h₀
  · refine funded_cell (l := 8250) (r := 8500) hp hz hb.1 Check.high_8250_8500 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (8625/10000) with hu|h₀
  · refine funded_cell (l := 8500) (r := 8625) hp hz hb.1 Check.high_8500_8625 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (8750/10000) with hu|h₀
  · refine funded_cell (l := 8625) (r := 8750) hp hz hb.1 Check.high_8625_8750 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (8875/10000) with hu|h₀
  · refine funded_cell (l := 8750) (r := 8875) hp hz hb.1 Check.high_8750_8875 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (9000/10000) with hu|h₀
  · refine funded_cell (l := 8875) (r := 9000) hp hz hb.1 Check.high_8875_9000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (9125/10000) with hu|h₀
  · refine funded_cell (l := 9000) (r := 9125) hp hz hb.1 Check.high_9000_9125 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (9250/10000) with hu|h₀
  · refine funded_cell (l := 9125) (r := 9250) hp hz hb.1 Check.high_9125_9250 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (9375/10000) with hu|h₀
  · refine funded_cell (l := 9250) (r := 9375) hp hz hb.1 Check.high_9250_9375 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (9500/10000) with hu|h₀
  · refine funded_cell (l := 9375) (r := 9500) hp hz hb.1 Check.high_9375_9500 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (9625/10000) with hu|h₀
  · refine funded_cell (l := 9500) (r := 9625) hp hz hb.1 Check.high_9500_9625 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  rcases le_total b (9750/10000) with hu|h₀
  · refine funded_cell (l := 9625) (r := 9750) hp hz hb.1 Check.high_9625_9750 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]
  have hu := hb.2
  refine funded_cell (l := 9750) (r := 10000) hp hz hb.1 Check.high_9750_10000 (by norm_num) (by norm_num) ?_; constructor <;> norm_num <;> linarith only [h₀,hu]

end JointEntropy.Hex
