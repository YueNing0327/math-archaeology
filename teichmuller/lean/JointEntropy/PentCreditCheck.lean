import JointEntropy.PentCreditPower

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Cert
theorem c0 : (q 0).Holds (0 : ℝ) := by convert holds_q 0 using 1; norm_num
theorem c1000 : (q 1000).Holds (1 : ℝ) := by convert holds_q 1000 using 1; norm_num
theorem c2000 : (q 2000).Holds (2 : ℝ) := by convert holds_q 2000 using 1; norm_num
theorem c2920 : (q 2920).Holds (2.92 : ℝ) := by convert holds_q 2920 using 1; norm_num
theorem c85 : (q 85).Holds (0.085 : ℝ) := by convert holds_q 85 using 1; norm_num
theorem c850 : (q 850).Holds (0.85 : ℝ) := by convert holds_q 850 using 1; norm_num
theorem c883 : (q 883).Holds (0.883 : ℝ) := by convert holds_q 883 using 1; norm_num
theorem c790 : (q 790).Holds (0.79 : ℝ) := by convert holds_q 790 using 1; norm_num
theorem c360 : (q 360).Holds (0.36 : ℝ) := by convert holds_q 360 using 1; norm_num
theorem c882 : (q 882).Holds (0.882 : ℝ) := by convert holds_q 882 using 1; norm_num
theorem c118 : (q 118).Holds (0.118 : ℝ) := by convert holds_q 118 using 1; norm_num
theorem c492 : (q 492).Holds (0.492 : ℝ) := by convert holds_q 492 using 1; norm_num
theorem c672 : (q 672).Holds (0.672 : ℝ) := by convert holds_q 672 using 1; norm_num
theorem c610 : (q 610).Holds (0.61 : ℝ) := by convert holds_q 610 using 1; norm_num
theorem c250 : (q 250).Holds (0.25 : ℝ) := by convert holds_q 250 using 1; norm_num
theorem c641 : (q 641).Holds (0.641 : ℝ) := by convert holds_q 641 using 1; norm_num
theorem c1001 : (q 1001).Holds (1.001 : ℝ) := by convert holds_q 1001 using 1; norm_num
theorem c500 : (q 500).Holds (0.5 : ℝ) := by convert holds_q 500 using 1; norm_num
theorem c520 : (q 520).Holds (0.52 : ℝ) := by convert holds_q 520 using 1; norm_num
theorem c152 : (q 152).Holds (0.152 : ℝ) := by convert holds_q 152 using 1; norm_num
theorem c1041 : (q 1041).Holds (1.041 : ℝ) := by convert holds_q 1041 using 1; norm_num
theorem c6000 : (q 6000).Holds (6 : ℝ) := by convert holds_q 6000 using 1; norm_num
theorem c1061 : (q 1061).Holds (1.061 : ℝ) := by convert holds_q 1061 using 1; norm_num
theorem c3000 : (q 3000).Holds (3 : ℝ) := by convert holds_q 3000 using 1; norm_num
theorem c9 : (q 9).Holds (0.009 : ℝ) := by convert holds_q 9 using 1; norm_num
theorem c342 : (q 342).Holds (0.342 : ℝ) := by convert holds_q 342 using 1; norm_num
theorem c650 : (q 650).Holds (0.65 : ℝ) := by convert holds_q 650 using 1; norm_num
theorem c980 : (q 980).Holds (0.98 : ℝ) := by convert holds_q 980 using 1; norm_num
theorem c509 : (q 509).Holds (0.509 : ℝ) := by convert holds_q 509 using 1; norm_num
theorem c514 : (q 514).Holds (0.514 : ℝ) := by convert holds_q 514 using 1; norm_num
theorem c530 : (q 530).Holds (0.53 : ℝ) := by convert holds_q 530 using 1; norm_num
theorem c873 : (q 873).Holds (0.873 : ℝ) := by convert holds_q 873 using 1; norm_num
theorem c894 : (q 894).Holds (0.894 : ℝ) := by convert holds_q 894 using 1; norm_num
theorem c32 : (q 32).Holds (0.032 : ℝ) := by convert holds_q 32 using 1; norm_num
theorem c100 : (q 100).Holds (0.1 : ℝ) := by convert holds_q 100 using 1; norm_num
theorem c10 : (q 10).Holds (0.01 : ℝ) := by convert holds_q 10 using 1; norm_num
theorem c8000 : (q 8000).Holds (8 : ℝ) := by convert holds_q 8000 using 1; norm_num
theorem c17 : (q 17).Holds (0.017 : ℝ) := by convert holds_q 17 using 1; norm_num
theorem c16 : (q 16).Holds (0.016 : ℝ) := by convert holds_q 16 using 1; norm_num
theorem c171 : (q 171).Holds (0.171 : ℝ) := by convert holds_q 171 using 1; norm_num
theorem c163 : (q 163).Holds (0.163 : ℝ) := by convert holds_q 163 using 1; norm_num
def big (a b : I) := -((-a).cap (-b))
theorem big_ok {a b : I} {x y : ℝ} (ha : a.Holds x) (hb : b.Holds y) :
    (big a b).Holds (max x y) := by
  have he : -min (-x) (-y) = max x y := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,min_eq_right (neg_le_neg h),neg_neg]
    · rw [max_eq_left h,min_eq_left (neg_le_neg h),neg_neg]
  rw [← he]; exact (ha.neg.cap hb.neg).neg
def price (a b m : I) :=
  (q 0).le a && (q 0).le b && (big a b).le m &&
    (big a b * big a b + q 2920 * (a.cap b * a.cap b)).le ((m-big a b)*(m-big a b))
theorem price_ok {a b m : I} {x y z : ℝ} (ha : a.Holds x) (hb : b.Holds y) (hm : m.Holds z)
    (hh : price a b m = true) : 0 ≤ x ∧ 0 ≤ y ∧ M x y ≤ z := by
  simp only [price,Bool.and_eq_true] at hh
  have ht := big_ok ha hb
  have hn := ha.cap hb
  refine ⟨c0.le ha hh.1.1.1,c0.le hb hh.1.1.2,?_⟩
  rw [M,add_comm,← le_sub_iff_add_le,Real.sqrt_le_iff,sq,sq,sq]
  exact ⟨sub_nonneg.mpr (ht.le hm hh.1.2),
    ((ht.mul ht).add (c2920.mul (hn.mul hn))).le ((hm.sub ht).mul (hm.sub ht)) hh.2⟩
structure Hint where
  m : ℕ
  y : ℕ
def test (x t f j a : I) (h : Hint) : Bool :=
  decide (h.m ≤ D) && decide (h.y ≤ D) && price f j (pt h.m) &&
    powTest ((q 1000+pt h.m)/q 2000) h.y &&
    powTest (big (q 0) ((a-t*j)/(q 2000*x))) (D-h.y)
variable {γ X τ f j A J : ℝ} {x t b c a z : I}
theorem test_ok (hg : γ ∈ Icc (0.873:ℝ) 0.894) (r : Rate γ X τ)
    (hx : x.Holds X) (ht : t.Holds τ) (hb : b.Holds f) (hc : c.Holds j) (ha : a.Holds A)
    {h : Hint} (hh : test x t b c a h = true) : Good γ X τ f j A := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨hf,hj,hm⟩ := price_ok hb hc (pt_ok _) hh.1.1.2
  exact power_gain r hf hj hm (val_one hh.1.1.1.1) hh.1.1.1.2
    (powTest_sound ((c1000.add (pt_ok _)).div c2000) (by have := val_nn h.m; positivity)
      hh.1.1.1.2 hh.1.2 hg)
    (powTest_sound (big_ok c0 ((ha.sub (ht.mul hc)).div (c2000.mul hx)))
      (le_max_left _ _) (Nat.sub_le _ _) hh.2 hg)
def topI (t z a : I) := if t.le (q 0) then z else z.cap (a/t)
theorem topI_ok (ht : t.Holds τ) (hz : z.Holds J) (ha : a.Holds A) (hn : 0 ≤ τ) :
    (topI t z a).Holds (Top τ J A) := by
  unfold topI Top; split
  · rw [ite_eq_left (hn.antisymm (ht.le c0 ‹_›)).symm]; exact hz
  · split
    · intro h
      change (z.ok && (a.ok && t.pos)) = true at h
      simp only [Bool.and_eq_true] at h
      have hpos := ht.pos h.2.2
      linarith
    · exact hz.cap (ha.div ht)
structure Pair where
  left : Hint
  right : Hint
def edgeTest (x t z b a : I) (h : Pair) := test x t b (q 0) a h.left && test x t b (topI t z a) a h.right
theorem edge_ok (hg : γ ∈ Icc (0.873:ℝ) 0.894) (r : Rate γ X τ)
    (hx : x.Holds X) (ht : t.Holds τ) (hz : z.Holds J) (hb : b.Holds f) (ha : a.Holds A)
    {h : Pair} (hh : edgeTest x t z b a h = true) : Edge γ X τ J f A := by
  simp only [edgeTest,Bool.and_eq_true] at hh
  exact ⟨test_ok hg r hx ht hb c0 ha hh.1,test_ok hg r hx ht hb (topI_ok ht hz ha r.nn) ha hh.2⟩
end JointEntropy.PentCredit
