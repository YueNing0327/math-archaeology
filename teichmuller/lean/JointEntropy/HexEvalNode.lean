import JointEntropy.HexEvalTest
import JointEntropy.HexEvalSlab
import JointEntropy.HexEvalPass

/-! A node checks both n endpoints. Each board covers the four possible
sign/slope pairs and each of those covers the three closed u bands and
both cap branches. At u = 0 we always use band zero. -/
namespace JointEntropy.Hex.Eval.Check
open JointEntropy.Cert Set

private theorem scene_band (s : Scene) :
    ∃ b : ℤ, (b=0 ∨ b=1 ∨ b=2) ∧ (band b).Holds s.u ∧ (s.u=0 → b=0) := by
  rcases le_or_gt s.u 0.12 with h | h
  · refine ⟨0, Or.inl rfl, ?_, fun _ => rfl⟩
    change (bounds 0 120).Holds s.u
    exact bounds_holds (by norm_num; exact ⟨s.hu.1,by linarith only [h]⟩)
  rcases le_or_gt s.u 0.31 with h' | h'
  · refine ⟨1, Or.inr (Or.inl rfl), ?_, fun hz => by linarith only [h,hz]⟩
    change (bounds 120 310).Holds s.u
    exact bounds_holds (by norm_num; exact ⟨by linarith only [h],by linarith only [h']⟩)
  refine ⟨2, Or.inr (Or.inr rfl), ?_, fun hz => by linarith only [h,hz]⟩
  intro _
  change v (q 310).lo ≤ s.u ∧ s.u ≤ v (6932*10^38)
  have lo : v (q 310).lo = 0.31 := by norm_num [v, Cert.S, q]
  have hi : v (6932*10^38) = 0.6932 := by norm_num [v, Cert.S]
  rw [lo,hi]
  exact ⟨h'.le,s.hu.2.trans (by linarith only [Real.log_two_lt_d9])⟩

variable {G D S K₀ K W N : I} {e : List Ticket}

private theorem fees_ticket {pos : Bool} {j b : ℤ} (low : Bool)
    (hb : b=0 ∨ b=1 ∨ b=2) (hc : fees G D S K₀ K W N pos j e = true) :
    ∃ t : Ticket, pass G D S K₀ K W N pos low j b t = true := by
  unfold fees at hc
  split at hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hc
    rcases hb with rfl|rfl|rfl <;> cases low
    · exact ⟨_, h₀⟩
    · exact ⟨_, h₁⟩
    · exact ⟨_, h₂⟩
    · exact ⟨_, h₃⟩
    · exact ⟨_, h₄⟩
    · exact ⟨_, h₅⟩
  · contradiction

private theorem board_fees {pos : Bool} {m : ℝ}
    (hm : GoodSlope pos m) (hc : board G D S K₀ K W N e = true) :
    ∃ (j : ℤ) (L : List Ticket), m=(j:ℝ)/10000 ∧ m ∈ Icc 0 M ∧
      fees G D S K₀ K W N pos j L = true := by
  simp only [board, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hc
  cases pos
  · change m = 0 at hm
    subst m
    exact ⟨0,e,by norm_num,by norm_num [M],h₀⟩
  · change m = 0 ∨ m = 1/2 ∨ m = M at hm
    rcases hm with rfl|rfl|rfl
    · exact ⟨0,e.drop 6,by norm_num,by norm_num [M],h₁⟩
    · exact ⟨5000,e.drop 12,by norm_num,by norm_num [M],h₂⟩
    · exact ⟨10472,e.drop 18,by norm_num [M],by norm_num [M],h₃⟩

private theorem board_sound (safe : ∀ j, (row j).Safe)
    {g d a k x w n m : ℝ} {s : Scene}
    (hg : G.Holds g) (hd : D.Holds d) (ha : S.Holds a) (hk : K₀.Holds k)
    (hx : K.Holds x) (hw : W.Holds w) (hn : N.Holds n)
    (hg' : 0 < g) (hd' : 0 < d) (hk' : 2 ≤ k) (hx' : x ∈ Ioc (0:ℝ) k)
    (hn' : n ∈ Icc (0:ℝ) 9) (hm : GoodSlope s.positive m)
    (hc : board G D S K₀ K W N e = true) :
    raw s g d a k x w n m ≤ -tax s.positive := by
  obtain ⟨j,L,hm₁,hm₂,hf⟩ := board_fees hm hc
  obtain ⟨b,hb,hu,hz⟩ := scene_band s
  obtain ⟨t,ht⟩ := fees_ticket s.low hb hf
  exact pass_sound safe (s := s) hg hd ha hk hx hw hn hg' hd' hk' hx' hn' hm₁ hm₂ hu hz ht

theorem node_sound (safe : ∀ j, (row j).Safe)
    {G D S K₀ K W : I} {g d a k x w : ℝ} {e : List Ticket}
    (hg : G.Holds g) (hd : D.Holds d) (ha : S.Holds a) (hk : K₀.Holds k)
    (hx : K.Holds x) (hw : W.Holds w) (hc : node G D S K₀ K W e = true) :
    0 < g ∧ 0 < d ∧ Node g d a k x w := by
  simp only [node, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hg₀,hd₀⟩,hk₀⟩,hx₀⟩,hxk⟩,h₀⟩,h₉⟩ := hc
  have hq₀ : (q 0).Holds 0 := by simpa using holds_q 0
  have hq₁ : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
  have hq₂ : (q 2000).Holds 2 := by convert holds_q 2000 using 1; norm_num
  have hq₉ : (q 9000).Holds 9 := by convert holds_q 9000 using 1; norm_num
  have hg' := hg.pos hg₀
  have hd' := hd.pos hd₀
  have hk' := hq₂.le hk hk₀
  have hx' : x ∈ Ioc (0:ℝ) k := ⟨hx.pos hx₀,hx.le hk hxk⟩
  have hdg := (hq₁.add hg).mul hd
  have hp : 0 < (1+g)*d := by positivity
  refine ⟨hg',hd',?_⟩
  intro s n m hn hm
  rcases hn with rfl|rfl
  · exact board_sound safe (s := s) hg hdg ha hk hx hw hq₀ hg' hp hk' hx' (by norm_num) hm h₀
  have hu : min (k-1) 9 ∈ Icc (0:ℝ) 9 :=
    ⟨le_min (by linarith only [hk']) (by norm_num), min_le_right _ _⟩
  exact board_sound safe (s := s) hg hdg ha hk hx hw ((hk.sub hq₁).cap hq₉)
    hg' hp hk' hx' hu hm h₉

end JointEntropy.Hex.Eval.Check
