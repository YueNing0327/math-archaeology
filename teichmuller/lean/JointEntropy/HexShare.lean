import JointEntropy.Endpoint
import JointEntropy.HexCollectGaps
import JointEntropy.IntervalExp

/-! six-next.md §2. The exponent is a whole real interval. Normalizing
all three bases before exponentiation preserves the small excess over
0.6501388, including the negative term from the endpoint increment. -/
open Set JointEntropy.Cert
namespace JointEntropy.Hex

variable {p : ℝ}

private def powerWindow : I :=
  ⟨7916330*10^36,7916331*10^36,true⟩

private theorem window_holds (hp : p ∈ Icc (7.91633:ℝ) 7.916331) : powerWindow.Holds p := by
  intro _
  norm_num [powerWindow, Cert.v, S]
  constructor <;> linarith only [hp.1, hp.2]

private def guess (n : ℤ) : I := ⟨(n-15)*10^29,(n+15)*10^29,true⟩

theorem share_bound (hp : p ∈ Icc (7.91633:ℝ) 7.916331) :
    let a := 2*Real.log 2 / 0.157
    1 ≤ a ∧ a+2 ≤ 11.70 ∧
      0.6501388 < ((a+2)/11.70)^p+(a/11.70)^p-((1:ℝ)/11.70)^p := by
  have one : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have two : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have hd : (q 157).Holds 0.157 := by convert holds_q 157 using 1; norm_num
  have hA : (q 11700).Holds 11.70 := by convert holds_q 11700 using 1; norm_num
  have ht : (q 6501388 / q 10000000).Holds 0.6501388 := by
    convert (holds_q 6501388).div (holds_q 10000000) using 1
    norm_num
  have ha := (two.mul (two.log ⟨6931471805598*10^29,6931471805600*10^29,true⟩)).div hd
  have hw := window_holds hp
  have hX := ((ha.add two).div hA).pow hw (guess (-772779784971))
  have hY := (ha.div hA).pow hw (guess (-2814451081916))
  have hZ := (one.div hA).pow hw (guess (-24595888418037))
  exact ⟨one.le ha (by decide +kernel), (ha.add two).le hA (by decide +kernel),
    ht.lt ((hX.add hY).sub hZ) (by decide +kernel)⟩

theorem share_budget (hp : p ∈ Icc (7.91633:ℝ) 7.916331) :
    let a := 2*Real.log 2 / 0.157
    0.65*(11.70:ℝ)^p ≤ (a+2)^p+a^p-1 := by
  obtain ⟨h, _, hf⟩ := share_bound hp
  have hzero := zero_le_one.trans h
  have hA : (0:ℝ) < 11.70 := by norm_num
  rw [Real.div_rpow (by positivity) hA.le, Real.div_rpow hzero hA.le,
    Real.div_rpow zero_le_one hA.le, Real.one_rpow] at hf
  dsimp only
  rw [← le_div_iff₀ (Real.rpow_pos_of_pos hA p), sub_div, add_div]
  exact le_trans (by norm_num) hf.le

theorem endpoint_payment {Y l g v : ℝ} (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hY : 0 ≤ Y) (hv : 0 ≤ v) (hl : v ≤ l/2) (hg : (2*Real.log 2/0.157)*v ≤ g) :
    let w := endpointWeight p 1 Y
    w (l-v)+0.65*w (11.70*v)+(1-0.65)*w 0 ≤ w (l+g)+w g :=
  JointEntropy.endpoint_payment (by linarith only [hp.1]) zero_le_one hY
    (share_bound hp).1 (by norm_num) (by norm_num) (share_budget hp) hv hl hg

theorem can_pay (hp : p ∈ Icc (7.91633:ℝ) 7.916331) : Grid.Six.CanPay p 0.65 11.70 :=
  fun hY hv hl hg => endpoint_payment hp hY hv hl hg

end JointEntropy.Hex

