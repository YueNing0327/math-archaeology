import JointEntropy.HexEvalSeries
import JointEntropy.HexEvalEnergy
import JointEntropy.HexEvalIncome
import JointEntropy.CellsHexGeo
import JointEntropy.CellsHexEval

/-! Both evaluation grids carry their Lean proofs. All variables not
among the sampled vertices have already been interpolated or bounded. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert Set
open JointEntropy.Hex.Check (exponents)
private def guess (a b : ℤ) : I := ⟨a * 10^28, b * 10^28, true⟩

variable {z p b : ℝ}
private theorem part {l r i j d a : ℤ} {h : List I}
    (hp : p ∈ Icc (7.91633:ℝ) 7.916331) (hz : 0 < z)
    (hb : b ∈ Ioc (0:ℝ) 1) (h₁ : series (tick i) (tick d) (tick a))
    (h₂ : series (tick j) (tick d) (tick a))
    (ht : gains (bounds l r) exponents (tick i) (tick j) (tick d) (tick a) h = true)
    (hc : z ∈ Icc ((l:ℝ)/1000) ((r:ℝ)/1000)) : Energy p z b := by
  have hpe : exponents.Holds p := by
    intro _
    norm_num [exponents,v,Cert.S]
    constructor <;> linarith only [hp.1,hp.2]
  obtain ⟨hp₀,hg,hd,ha⟩ := gains_sound (bounds_holds hc) hpe (tick_holds i)
    (tick_holds j) (tick_holds d) (tick_holds a) (by linarith only [hp.1]) hz ht
  obtain ⟨hi,hi'⟩ := h₁.clears safe_row (tick_holds i) (tick_holds d) (tick_holds a)
  obtain ⟨_,hj⟩ := h₂.clears safe_row (tick_holds j) (tick_holds d) (tick_holds a)
  intro n u y ℓ k hn
  exact energy_of_scene hp₀ hb (height hi.le hg hd ha hi' hj) hn

private theorem bank_0_0 : series (tick 627981) (tick 64131527) (tick 1357745881) :=
  ⟨cert_0_0_2000,cert_0_0_2400,cert_0_0_3000,cert_0_0_5000,cert_0_0_7000,cert_0_0_10000,cert_0_0_12000⟩

private theorem bank_0_1 : series (tick 4967925) (tick 64131527) (tick 1357745881) :=
  ⟨cert_0_1_2000,cert_0_1_2400,cert_0_1_3000,cert_0_1_5000,cert_0_1_7000,cert_0_1_10000,cert_0_1_12000⟩

private theorem bank_1_0 : series (tick 4967923) (tick 49013106) (tick 1002439528) :=
  ⟨cert_1_0_2000,cert_1_0_2400,cert_1_0_3000,cert_1_0_5000,cert_1_0_7000,cert_1_0_10000,cert_1_0_12000⟩

private theorem bank_1_1 : series (tick 8825530) (tick 49013106) (tick 1002439528) :=
  ⟨cert_1_1_2000,cert_1_1_2400,cert_1_1_3000,cert_1_1_5000,cert_1_1_7000,cert_1_1_10000,cert_1_1_12000⟩

private theorem bank_2_0 : series (tick 8825527) (tick 44924952) (tick 907445474) :=
  ⟨cert_2_0_2000,cert_2_0_2400,cert_2_0_3000,cert_2_0_5000,cert_2_0_7000,cert_2_0_10000,cert_2_0_12000⟩

private theorem bank_2_1 : series (tick 11239849) (tick 44924952) (tick 907445474) :=
  ⟨cert_2_1_2000,cert_2_1_2400,cert_2_1_3000,cert_2_1_5000,cert_2_1_7000,cert_2_1_10000,cert_2_1_12000⟩

private theorem bank_3_0 : series (tick 11239846) (tick 43120507) (tick 865460325) :=
  ⟨cert_3_0_2000,cert_3_0_2400,cert_3_0_3000,cert_3_0_5000,cert_3_0_7000,cert_3_0_10000,cert_3_0_12000⟩

private theorem bank_3_1 : series (tick 12829998) (tick 43120507) (tick 865460325) :=
  ⟨cert_3_1_2000,cert_3_1_2400,cert_3_1_3000,cert_3_1_5000,cert_3_1_7000,cert_3_1_10000,cert_3_1_12000⟩

private theorem bank_4_0 : series (tick 12829993) (tick 41674407) (tick 831691773) :=
  ⟨cert_4_0_2000,cert_4_0_2400,cert_4_0_3000,cert_4_0_5000,cert_4_0_7000,cert_4_0_10000,cert_4_0_12000⟩

private theorem bank_4_1 : series (tick 14517835) (tick 41674407) (tick 831691773) :=
  ⟨cert_4_1_2000,cert_4_1_2400,cert_4_1_3000,cert_4_1_5000,cert_4_1_7000,cert_4_1_10000,cert_4_1_12000⟩

private theorem bank_5_0 : series (tick 14517830) (tick 40870807) (tick 812842983) :=
  ⟨cert_5_0_2000,cert_5_0_2400,cert_5_0_3000,cert_5_0_5000,cert_5_0_7000,cert_5_0_10000,cert_5_0_12000⟩

private theorem bank_5_1 : series (tick 15693683) (tick 40870807) (tick 812842983) :=
  ⟨cert_5_1_2000,cert_5_1_2400,cert_5_1_3000,cert_5_1_5000,cert_5_1_7000,cert_5_1_10000,cert_5_1_12000⟩

private theorem bank_6_0 : series (tick 15693678) (tick 40173839) (tick 796423425) :=
  ⟨cert_6_0_2000,cert_6_0_2400,cert_6_0_3000,cert_6_0_5000,cert_6_0_7000,cert_6_0_10000,cert_6_0_12000⟩

private theorem bank_6_1 : series (tick 16907444) (tick 40173839) (tick 796423425) :=
  ⟨cert_6_1_2000,cert_6_1_2400,cert_6_1_3000,cert_6_1_5000,cert_6_1_7000,cert_6_1_10000,cert_6_1_12000⟩

private theorem bank_7_0 : series (tick 16907439) (tick 39568138) (tick 782081516) :=
  ⟨cert_7_0_2000,cert_7_0_2400,cert_7_0_3000,cert_7_0_5000,cert_7_0_7000,cert_7_0_10000,cert_7_0_12000⟩

private theorem bank_7_1 : series (tick 18156921) (tick 39568138) (tick 782081516) :=
  ⟨cert_7_1_2000,cert_7_1_2400,cert_7_1_3000,cert_7_1_5000,cert_7_1_7000,cert_7_1_10000,cert_7_1_12000⟩

private theorem bank_8_0 : series (tick 18156915) (tick 39040711) (tick 769521860) :=
  ⟨cert_8_0_2000,cert_8_0_2400,cert_8_0_3000,cert_8_0_5000,cert_8_0_7000,cert_8_0_10000,cert_8_0_12000⟩

private theorem bank_8_1 : series (tick 19439957) (tick 39040711) (tick 769521860) :=
  ⟨cert_8_1_2000,cert_8_1_2400,cert_8_1_3000,cert_8_1_5000,cert_8_1_7000,cert_8_1_10000,cert_8_1_12000⟩

private theorem bank_9_0 : series (tick 19439951) (tick 38580554) (tick 758495488) :=
  ⟨cert_9_0_2000,cert_9_0_2400,cert_9_0_3000,cert_9_0_5000,cert_9_0_7000,cert_9_0_10000,cert_9_0_12000⟩

private theorem bank_9_1 : series (tick 20754460) (tick 38580554) (tick 758495488) :=
  ⟨cert_9_1_2000,cert_9_1_2400,cert_9_1_3000,cert_9_1_5000,cert_9_1_7000,cert_9_1_10000,cert_9_1_12000⟩

private theorem bank_10_0 : series (tick 20754453) (tick 38178322) (tick 748791913) :=
  ⟨cert_10_0_2000,cert_10_0_2400,cert_10_0_3000,cert_10_0_5000,cert_10_0_7000,cert_10_0_10000,cert_10_0_12000⟩

private theorem bank_10_1 : series (tick 22098411) (tick 38178322) (tick 748791913) :=
  ⟨cert_10_1_2000,cert_10_1_2400,cert_10_1_3000,cert_10_1_5000,cert_10_1_7000,cert_10_1_10000,cert_10_1_12000⟩

private theorem bank_11_0 : series (tick 22098404) (tick 37826069) (tick 740232646) :=
  ⟨cert_11_0_2000,cert_11_0_2400,cert_11_0_3000,cert_11_0_5000,cert_11_0_7000,cert_11_0_10000,cert_11_0_12000⟩

private theorem bank_11_1 : series (tick 23469879) (tick 37826069) (tick 740232646) :=
  ⟨cert_11_1_2000,cert_11_1_2400,cert_11_1_3000,cert_11_1_5000,cert_11_1_7000,cert_11_1_10000,cert_11_1_12000⟩

private theorem bank_12_0 : series (tick 23469871) (tick 37517022) (tick 732665887) :=
  ⟨cert_12_0_2000,cert_12_0_2400,cert_12_0_3000,cert_12_0_5000,cert_12_0_7000,cert_12_0_10000,cert_12_0_12000⟩

private theorem bank_12_1 : series (tick 24867025) (tick 37517022) (tick 732665887) :=
  ⟨cert_12_1_2000,cert_12_1_2400,cert_12_1_3000,cert_12_1_5000,cert_12_1_7000,cert_12_1_10000,cert_12_1_12000⟩

private theorem bank_13_0 : series (tick 24867017) (tick 37122044) (tick 722898692) :=
  ⟨cert_13_0_2000,cert_13_0_2400,cert_13_0_3000,cert_13_0_5000,cert_13_0_7000,cert_13_0_10000,cert_13_0_12000⟩

private theorem bank_13_1 : series (tick 27007101) (tick 37122044) (tick 722898692) :=
  ⟨cert_13_1_2000,cert_13_1_2400,cert_13_1_3000,cert_13_1_5000,cert_13_1_7000,cert_13_1_10000,cert_13_1_12000⟩

private theorem bank_14_0 : series (tick 27007092) (tick 36795327) (tick 714716658) :=
  ⟨cert_14_0_2000,cert_14_0_2400,cert_14_0_3000,cert_14_0_5000,cert_14_0_7000,cert_14_0_10000,cert_14_0_12000⟩

private theorem bank_14_1 : series (tick 29195581) (tick 36795327) (tick 714716658) :=
  ⟨cert_14_1_2000,cert_14_1_2400,cert_14_1_3000,cert_14_1_5000,cert_14_1_7000,cert_14_1_10000,cert_14_1_12000⟩

private theorem bank_15_0 : series (tick 29195571) (tick 36231206) (tick 700281951) :=
  ⟨cert_15_0_2000,cert_15_0_2400,cert_15_0_3000,cert_15_0_5000,cert_15_0_7000,cert_15_0_10000,cert_15_0_12000⟩

private theorem bank_15_1 : series (tick 34463155) (tick 36231206) (tick 700281951) :=
  ⟨cert_15_1_2000,cert_15_1_2400,cert_15_1_3000,cert_15_1_5000,cert_15_1_7000,cert_15_1_10000,cert_15_1_12000⟩

private theorem bank_16_0 : series (tick 34463143) (tick 35579732) (tick 682776568) :=
  ⟨cert_16_0_2000,cert_16_0_2400,cert_16_0_3000,cert_16_0_5000,cert_16_0_7000,cert_16_0_10000,cert_16_0_12000⟩

private theorem bank_16_1 : series (tick 46315954) (tick 35579732) (tick 682776568) :=
  ⟨cert_16_1_2000,cert_16_1_2400,cert_16_1_3000,cert_16_1_5000,cert_16_1_7000,cert_16_1_10000,cert_16_1_12000⟩

private theorem bank_17_0 : series (tick 46315937) (tick 35189908) (tick 671288452) :=
  ⟨cert_17_0_2000,cert_17_0_2400,cert_17_0_3000,cert_17_0_5000,cert_17_0_7000,cert_17_0_10000,cert_17_0_12000⟩

private theorem bank_17_1 : series (tick 67064624) (tick 35189908) (tick 671288452) :=
  ⟨cert_17_1_2000,cert_17_1_2400,cert_17_1_3000,cert_17_1_5000,cert_17_1_7000,cert_17_1_10000,cert_17_1_12000⟩

private theorem bank_18_0 : series (tick 67064599) (tick 35009336) (tick 664922892) :=
  ⟨cert_18_0_2000,cert_18_0_2400,cert_18_0_3000,cert_18_0_5000,cert_18_0_7000,cert_18_0_10000,cert_18_0_12000⟩

private theorem bank_18_1 : series (tick 143024212) (tick 35009336) (tick 664922892) :=
  ⟨cert_18_1_2000,cert_18_1_2400,cert_18_1_3000,cert_18_1_5000,cert_18_1_7000,cert_18_1_10000,cert_18_1_12000⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem short_window (hp : p ∈ Icc (7.91633:ℝ) 7.916331) : ShortWindow p := by
  intro z b hz hb n u y ℓ k hn
  have hz' : 0 < z := by linarith only [hz.1]
  have hl := hz.1.le
  rcases le_total z (1000/1000) with hu|hl
  · refine part (l := 750) (r := 1000) (h := [guess (-28768207245182) 3,guess 69314718055979 237501388792002,guess 9762737962536 9762737962543,guess 69314718056003 69314718056010,guess 9762737962536 69314718056010])
      hp hz' hb bank_0_0 bank_0_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1100/1000) with hu|hl
  · refine part (l := 1000) (r := 1100) (h := [guess (-3) 9531017980436,guess 38542729844399 69314718056010,guess 69314718055979 69314718055986,guess 113993422944482 113993422944489,guess 69314718055979 113993422944489])
      hp hz' hb bank_1_0 bank_1_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1150/1000) with hu|hl
  · refine part (l := 1100) (r := 1150) (h := [guess 9531017980429 13976194237519,guess 28574037638530 38542732892825,guess 113993416461828 113993416461835,guess 139214217343023 139214217343030,guess 113993416461828 139214217343030])
      hp hz' hb bank_2_0 bank_2_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1180/1000) with hu|hl
  · refine part (l := 1150) (r := 1180) (h := [guess 13976194237512 16551443847761,guess 23881845747036 28574041112227,guess 139214206840463 139214206840470,guess 154908553773825 154908553773832,guess 139214206840463 154908553773832])
      hp hz' hb bank_3_0 bank_3_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1210/1000) with hu|hl
  · refine part (l := 1180) (r := 1210) (h := [guess 16551443847754 19062035960868,guess 19977496697982 23881849263279,guess 154908540738563 154908540738570,guess 170878882898116 170878882898123,guess 154908540738563 170878882898123])
      hp hz' hb bank_4_0 bank_4_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1230/1000) with hu|hl
  · refine part (l := 1210) (r := 1230) (h := [guess 19062035960861 20701416938436,guess 17748854528408 19977500149848,guess 170878867287884 170878867287891,guess 181628123182074 181628123182081,guess 170878867287884 181628123182081])
      hp hz' hb bank_5_0 bank_5_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1250/1000) with hu|hl
  · refine part (l := 1230) (r := 1250) (h := [guess 20701416938429 22314355131424,guess 15780165513183 17748857895083,guess 181628105847270 181628105847277,guess 192427986785084 192427986785091,guess 181628105847270 192427986785091])
      hp hz' hb bank_6_0 bank_6_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1270/1000) with hu|hl
  · refine part (l := 1250) (r := 1270) (h := [guess 22314355131417 23901690047053,guess 14041332005948 15780168770667,guess 192427967728150 192427967728157,guess 203255021877825 203255021877832,guess 192427967728150 203255021877832])
      hp hz' hb bank_7_0 bank_7_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1290/1000) with hu|hl
  · refine part (l := 1270) (r := 1290) (h := [guess 23901690047046 25464221837362,guess 12505388578224 14041335137108,guess 203255001107233 203255001107240,guess 214088597300210 214088597300217,guess 203255001107233 214088597300217])
      hp hz' hb bank_8_0 bank_8_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1310/1000) with hu|hl
  · refine part (l := 1290) (r := 1310) (h := [guess 25464221837355 27002713721310,guess 11148296519409 12505391571574,guess 214088574829275 214088574829282,guess 224910716235541 224910716235548,guess 214088574829275 224910716235548])
      hp hz' hb bank_9_0 bank_9_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1330/1000) with hu|hl
  · refine part (l := 1310) (r := 1330) (h := [guess 27002713721303 28517894223370,guess 9948714460867 11148299368030,guess 224910692081385 224910692081392,guess 235705804556052 235705804556059,guess 224910692081385 235705804556059])
      hp hz' hb bank_10_0 bank_10_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1350/1000) with hu|hl
  · refine part (l := 1330) (r := 1350) (h := [guess 28517894223363 30010459245037,guess 8887759450883 9948717161479,guess 235705778738708 235705778738714,guess 246460488296606 246460488296613,guess 235705778738708 246460488296613])
      hp hz' hb bank_11_0 bank_11_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1370/1000) with hu|hl
  · refine part (l := 1350) (r := 1370) (h := [guess 30010459245030 31481073984007,guess 7948768998522 8887762003058,guess 246460460838259 246460460838266,guess 257163370891411 257163370891418,guess 246460460838259 257163370891418])
      hp hz' hb bank_12_0 bank_12_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1400/1000) with hu|hl
  · refine part (l := 1370) (r := 1400) (h := [guess 31481073984000 33647223662125,guess 6737363293692 7948771404022,guess 257163341815774 257163341815781,guess 273099923034105 273099923034112,guess 257163341815774 273099923034112])
      hp hz' hb bank_13_0 bank_13_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1430/1000) with hu|hl
  · refine part (l := 1400) (r := 1430) (h := [guess 33647223662118 35767444427185,guess 5725538551046 6737365485959,guess 273099891579087 273099891579094,guess 288872467660748 288872467660755,guess 273099891579087 288872467660755])
      hp hz' hb bank_14_0 bank_14_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1500/1000) with hu|hl
  · refine part (l := 1430) (r := 1500) (h := [guess 35767444427178 40546510810820,guess 3957146573794 5725540541412,guess 288872433883607 288872433883614,guess 324936747047323 324936747047330,guess 288872433883607 324936747047330])
      hp hz' hb bank_15_0 bank_15_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1650/1000) with hu|hl
  · refine part (l := 1500) (r := 1650) (h := [guess 40546510810813 50077528791252,guess 1880336659580 3957148146957,guess 324936708073913 324936708073920,guess 398310630233160 398310630233167,guess 324936708073913 398310630233167])
      hp hz' hb bank_16_0 bank_16_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  rcases le_total z (1900/1000) with hu|hl
  · refine part (l := 1650) (r := 1900) (h := [guess 50077528791245 64185388617243,guess 619367757143 1880337592416,guess 398310581088406 398310581088413,guess 508732149414871 508732149414878,guess 398310581088406 508732149414878])
      hp hz' hb bank_17_0 bank_17_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]
  have hu := hz.2
  · refine part (l := 1900) (r := 2780) (h := [guess 64185388617236 102245092770258,guess 30530092470 619368153465,guess 508732085625742 508732085625749,guess 809436527587539 809436527587546,guess 508732085625742 809436527587546])
      hp hz' hb bank_18_0 bank_18_1 (by decide +kernel) ?_ hn
    constructor <;> norm_num <;> linarith only [hl,hu]

end JointEntropy.Hex.Eval.Check
