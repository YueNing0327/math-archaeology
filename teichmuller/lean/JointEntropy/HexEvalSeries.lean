import JointEntropy.HexEvalTangent
import JointEntropy.HexEvalNode
import JointEntropy.HexEvalHeight

/-! One common rounded pair at each break suffices to test the
tangents from both sides. There is no rounding of the input k. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert Set

private def guess (a b : ℤ) : I := ⟨a * 10^28, b * 10^28, true⟩

def series (g d a : I) : Prop :=
  (∃ e, node g d a (q 2000) (tick 99792925) (tick 183078) e = true) ∧
  (∃ e, node g d a (q 2400) (tick 134405872) (tick 5701882) e = true) ∧
  (∃ e, node g d a (q 3000) (tick 187625580) (tick 12771323) e = true) ∧
  (∃ e, node g d a (q 5000) (tick 378059844) (tick 22563588) e = true) ∧
  (∃ e, node g d a (q 7000) (tick 573875784) (tick 26697027) e = true) ∧
  (∃ e, node g d a (q 10000) (tick 870294266) (tick 30198441) e = true) ∧
  (∃ e, node g d a (q 12000) (tick 1061370563) (tick 38629437) e = true)

private theorem bridge0 {g d a : ℝ} (hg : 0<g) (hd : 0<d)
    (ha : Node g d a 2 ((99792925 : ℤ)/100000000) ((183078 : ℤ)/100000000)) (hb : Node g d a 2.4 ((134405872 : ℤ)/100000000) ((5701882 : ℤ)/100000000)) :
    Settled g d a 2 2.4 := by
  have hx : (q 2200).Holds 2.2 := by convert holds_q 2200 using 1; norm_num
  have hl : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have hr : (q 2400).Holds 2.4 := by convert holds_q 2400 using 1; norm_num
  exact slab (x := 2.2) hg.le hd.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (node_tangent (h := guess (-60613580357035) (-60613580357028)) hg hd hx hl (tick_holds 99792925) (tick_holds 183078) (by decide +kernel) ha)
    (node_tangent (h := guess (-60613580357035) (-60613580357028)) hg hd hx hr (tick_holds 134405872) (tick_holds 5701882) (by decide +kernel) hb)

private theorem bridge1 {g d a : ℝ} (hg : 0<g) (hd : 0<d)
    (ha : Node g d a 2.4 ((134405872 : ℤ)/100000000) ((5701882 : ℤ)/100000000)) (hb : Node g d a 3 ((187625580 : ℤ)/100000000) ((12771323 : ℤ)/100000000)) :
    Settled g d a 2.4 3 := by
  have hx : (q 2700).Holds 2.7 := by convert holds_q 2700 using 1; norm_num
  have hl : (q 2400).Holds 2.4 := by convert holds_q 2400 using 1; norm_num
  have hr : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
  exact slab (x := 2.7) hg.le hd.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (node_tangent (h := guess (-46262352194815) (-46262352194808)) hg hd hx hl (tick_holds 134405872) (tick_holds 5701882) (by decide +kernel) ha)
    (node_tangent (h := guess (-46262352194815) (-46262352194808)) hg hd hx hr (tick_holds 187625580) (tick_holds 12771323) (by decide +kernel) hb)

private theorem bridge2 {g d a : ℝ} (hg : 0<g) (hd : 0<d)
    (ha : Node g d a 3 ((187625580 : ℤ)/100000000) ((12771323 : ℤ)/100000000)) (hb : Node g d a 5 ((378059844 : ℤ)/100000000) ((22563588 : ℤ)/100000000)) :
    Settled g d a 3 5 := by
  have hx : (q 4000).Holds 4 := by convert holds_q 4000 using 1; norm_num
  have hl : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
  have hr : (q 5000).Holds 5 := by convert holds_q 5000 using 1; norm_num
  exact slab (x := 4) hg.le hd.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (node_tangent (h := guess (-28768207245182) (-28768207245175)) hg hd hx hl (tick_holds 187625580) (tick_holds 12771323) (by decide +kernel) ha)
    (node_tangent (h := guess (-28768207245182) (-28768207245175)) hg hd hx hr (tick_holds 378059844) (tick_holds 22563588) (by decide +kernel) hb)

private theorem bridge3 {g d a : ℝ} (hg : 0<g) (hd : 0<d)
    (ha : Node g d a 5 ((378059844 : ℤ)/100000000) ((22563588 : ℤ)/100000000)) (hb : Node g d a 7 ((573875784 : ℤ)/100000000) ((26697027 : ℤ)/100000000)) :
    Settled g d a 5 7 := by
  have hx : (q 6000).Holds 6 := by convert holds_q 6000 using 1; norm_num
  have hl : (q 5000).Holds 5 := by convert holds_q 5000 using 1; norm_num
  have hr : (q 7000).Holds 7 := by convert holds_q 7000 using 1; norm_num
  exact slab (x := 6) hg.le hd.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (node_tangent (h := guess (-18232155679399) (-18232155679392)) hg hd hx hl (tick_holds 378059844) (tick_holds 22563588) (by decide +kernel) ha)
    (node_tangent (h := guess (-18232155679399) (-18232155679392)) hg hd hx hr (tick_holds 573875784) (tick_holds 26697027) (by decide +kernel) hb)

private theorem bridge4 {g d a : ℝ} (hg : 0<g) (hd : 0<d)
    (ha : Node g d a 7 ((573875784 : ℤ)/100000000) ((26697027 : ℤ)/100000000)) (hb : Node g d a 10 ((870294266 : ℤ)/100000000) ((30198441 : ℤ)/100000000)) :
    Settled g d a 7 10 := by
  have hx : (q 8500).Holds 8.5 := by convert holds_q 8500 using 1; norm_num
  have hl : (q 7000).Holds 7 := by convert holds_q 7000 using 1; norm_num
  have hr : (q 10000).Holds 10 := by convert holds_q 10000 using 1; norm_num
  exact slab (x := 8.5) hg.le hd.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (node_tangent (h := guess (-12516314295404) (-12516314295397)) hg hd hx hl (tick_holds 573875784) (tick_holds 26697027) (by decide +kernel) ha)
    (node_tangent (h := guess (-12516314295404) (-12516314295397)) hg hd hx hr (tick_holds 870294266) (tick_holds 30198441) (by decide +kernel) hb)

private theorem bridge5 {g d a : ℝ} (hg : 0<g) (hd : 0<d)
    (ha : Node g d a 10 ((870294266 : ℤ)/100000000) ((30198441 : ℤ)/100000000)) (hb : Node g d a 12 ((1061370563 : ℤ)/100000000) ((38629437 : ℤ)/100000000)) :
    Settled g d a 10 12 := by
  have hx : (q 11000).Holds 11 := by convert holds_q 11000 using 1; norm_num
  have hl : (q 10000).Holds 10 := by convert holds_q 10000 using 1; norm_num
  have hr : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num
  exact slab (x := 11) hg.le hd.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (node_tangent (h := guess (-9531017980436) (-9531017980429)) hg hd hx hl (tick_holds 870294266) (tick_holds 30198441) (by decide +kernel) ha)
    (node_tangent (h := guess (-9531017980436) (-9531017980429)) hg hd hx hr (tick_holds 1061370563) (tick_holds 38629437) (by decide +kernel) hb)


set_option maxHeartbeats 800000 in
theorem series.clears (safe : ∀ j, (row j).Safe)
    {G D S : I} {g d a : ℝ} (hg : G.Holds g) (hd : D.Holds d) (ha : S.Holds a)
    (h : series G D S) : 0<g ∧ Cleared g d a := by
  obtain ⟨⟨e0,h0⟩,⟨e1,h1⟩,⟨e2,h2⟩,⟨e3,h3⟩,⟨e4,h4⟩,⟨e5,h5⟩,⟨e6,h6⟩⟩ := h
  have k0 : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  obtain ⟨hg₀,hd₀,p0⟩ := node_sound safe hg hd ha k0 (tick_holds 99792925) (tick_holds 183078) h0
  have k1 : (q 2400).Holds 2.4 := by convert holds_q 2400 using 1; norm_num
  obtain ⟨_,_,p1⟩ := node_sound safe hg hd ha k1 (tick_holds 134405872) (tick_holds 5701882) h1
  have k2 : (q 3000).Holds 3 := by convert holds_q 3000 using 1; norm_num
  obtain ⟨_,_,p2⟩ := node_sound safe hg hd ha k2 (tick_holds 187625580) (tick_holds 12771323) h2
  have k3 : (q 5000).Holds 5 := by convert holds_q 5000 using 1; norm_num
  obtain ⟨_,_,p3⟩ := node_sound safe hg hd ha k3 (tick_holds 378059844) (tick_holds 22563588) h3
  have k4 : (q 7000).Holds 7 := by convert holds_q 7000 using 1; norm_num
  obtain ⟨_,_,p4⟩ := node_sound safe hg hd ha k4 (tick_holds 573875784) (tick_holds 26697027) h4
  have k5 : (q 10000).Holds 10 := by convert holds_q 10000 using 1; norm_num
  obtain ⟨_,_,p5⟩ := node_sound safe hg hd ha k5 (tick_holds 870294266) (tick_holds 30198441) h5
  have k6 : (q 12000).Holds 12 := by convert holds_q 12000 using 1; norm_num
  obtain ⟨_,_,p6⟩ := node_sound safe hg hd ha k6 (tick_holds 1061370563) (tick_holds 38629437) h6
  refine ⟨hg₀,?_⟩
  intro s k n m hk hn hnk hm
  rcases le_total k 2.4 with hu|hk
  · exact bridge0 hg₀ hd₀ p0 p1 s ⟨hk,hu⟩ hn hnk hm
  rcases le_total k 3 with hu|hk
  · exact bridge1 hg₀ hd₀ p1 p2 s ⟨hk,hu⟩ hn hnk hm
  rcases le_total k 5 with hu|hk
  · exact bridge2 hg₀ hd₀ p2 p3 s ⟨hk,hu⟩ hn hnk hm
  rcases le_total k 7 with hu|hk
  · exact bridge3 hg₀ hd₀ p3 p4 s ⟨hk,hu⟩ hn hnk hm
  rcases le_total k 10 with hu|hk
  · exact bridge4 hg₀ hd₀ p4 p5 s ⟨hk,hu⟩ hn hnk hm
  rcases le_total k 12 with hu|hk
  · exact bridge5 hg₀ hd₀ p5 p6 s ⟨hk,hu⟩ hn hnk hm
  exact beyond hg₀.le hd₀.le
    (node_finish hg₀ hd₀ (tick_holds 1061370563) (tick_holds 38629437) (by decide +kernel) p6)
    s hk hn hnk hm

end JointEntropy.Hex.Eval.Check
