import JointEntropy.HexEvalTest
import JointEntropy.HexEvalDuel
import JointEntropy.HexGeoRowBound
import JointEntropy.HexEvalCost

/-! One accepted dual ticket. The geometry rows are supplied separately:
the checker never assumes the correctness of a logarithmic hint, and
both the incoming slope and zero-width rate are matched to the scene. -/

namespace JointEntropy.Hex.Eval.Check
open Set JointEntropy.Cert
open JointEntropy.Hex.Check (face_holds)
open JointEntropy.Hex.ReserveMid (zero one two)

private theorem slope_holds {r : Row} {j : ℤ} {m : ℝ} (hj : r.slope = j)
    (hm : m = (j:ℝ)/10000) : r.m.Holds m := by
  rw [Row.m,hj,hm]
  convert (holds_q j).div (holds_q 10000) using 1
  push_cast
  ring

private theorem ticket_rate {r : Row} {s : Scene} {b : ℤ}
    (hl : 0 ≤ r.rate) (hu : r.rate ≤ 2000)
    (hp : s.positive = true → r.rate ≤ 1000) (h0 : b = 0 → r.rate = 0)
    (hz : s.u = 0 → b = 0) :
    ∃ R, r.R.Holds R ∧ R ∈ Icc (0:ℝ) 2 ∧
      (s.positive = true → R ≤ 1) ∧ (s.u = 0 → R = 0) := by
  refine ⟨(r.rate:ℝ)/1000, holds_q _, ⟨?_,?_⟩, ?_, ?_⟩
  · exact div_nonneg (by exact_mod_cast hl) (by norm_num)
  · have h : (r.rate:ℝ) ≤ 2000 := by exact_mod_cast hu
    linarith only [h]
  · intro h
    have h' : (r.rate:ℝ) ≤ 1000 := by exact_mod_cast hp h
    linarith only [h']
  · intro h
    rw [h0 (hz h), Int.cast_zero, zero_div]

private theorem ticket_value (s : Scene) {r : Row} {m R : ℝ}
    (hm : r.m.Holds m) (hr : r.R.Holds R) :
    (if s.positive then q 1000-r.R+r.m else q 0).Holds (s.v m R) := by
  unfold Scene.v
  split
  · exact (one.sub hr).add hm
  · exact zero

private theorem tax_holds (p : Bool) :
    (if p then q 38 else q 0).Holds (tax p) := by
  have ht : (q 38).Holds 0.038 := by convert holds_q 38 using 1; norm_num
  cases p
  · exact zero
  · exact ht

theorem pass_sound (safe : ∀ j, (row j).Safe) {G D S K₀ K W N : I}
    {g d a k x w n m : ℝ} {s : Scene} {j b : ℤ} {e : Ticket}
    (hg : G.Holds g) (hd : D.Holds d) (ha : S.Holds a)
    (hk : K₀.Holds k) (hx : K.Holds x) (hw : W.Holds w) (hn : N.Holds n)
    (hg' : 0 < g) (hd' : 0 < d) (hk' : 2 ≤ k) (hx' : x ∈ Ioc 0 k)
    (hn' : n ∈ Icc 0 9) (hm : m = (j:ℝ)/10000) (hm' : m ∈ Icc 0 M)
    (hu : (band b).Holds s.u) (hz : s.u = 0 → b = 0)
    (hc : pass G D S K₀ K W N s.positive s.low j b e = true) :
    raw s g d a k x w n m ≤ -tax s.positive := by
  simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨htag,hidx,hslope,horder,hlo,hhi,hpos,hzero⟩,hqlo⟩,hqhi⟩,hcheck⟩ := hc
  obtain ⟨R,hr,hr',hrp,hrz⟩ := ticket_rate hlo hhi hpos hzero hz
  have hM := slope_holds hslope hm
  obtain ⟨C,hC,hgeom⟩ := Row.bound (safe e.j) htag horder hr hM hn hm' hn' hr' hrp
    (by rw [hidx]; exact hu)
  have hq := tick_holds e.w
  have hq' : (e.w:ℝ)/100000000 ∈ Icc (0:ℝ) (2*g) :=
    ⟨zero.le hq hqlo, hq.le (two.mul hg) hqhi⟩
  have hfee := fee_sound ((one.add hn).mul hg) hr (hint e.h 0)
  have hduel := duel_sound hk hx hg hd hr (ticket_value s hM hr) hq s.low e.h
  have hstart : (q 2157).Holds 2.157 := by convert holds_q 2157 using 1; norm_num
  have hsum := (((((hstart.add (face_holds.mul hw)).sub ha).add hC).add hfee).add hduel)
  have hcap := hsum.le (tax_holds s.positive).neg hcheck
  refine (raw_bound s hg' hd' hk' hx' hn'.1 hm'.1 hr'.1 hrp hrz hq').trans ?_
  exact le_trans (add_le_add (add_le_add (add_le_add le_rfl hgeom) le_rfl) le_rfl) hcap

end JointEntropy.Hex.Eval.Check
