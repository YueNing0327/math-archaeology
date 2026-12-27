import JointEntropy.PentCreditBase

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

variable {γ X τ a b f g j k A B : ℝ}
structure Rate (γ X τ : ℝ) : Prop where
  exp : γ ∈ Ioc (0:ℝ) 1
  pos : 0 < X
  nn : 0 ≤ τ
structure Good (γ X τ f j A : ℝ) : Prop where
  fnn : 0 ≤ f
  jnn : 0 ≤ j
  cap : M f j ≤ 1
  gain : A ≤ X * dualGain γ (M f j) + τ*j

theorem side_mix (ha : 0 ≤ a) (hb : 0 ≤ b) (f g j k : ℝ) :
    side (a*f+b*g) (a*j+b*k) ≤ a*side f j+b*side g k := by
  have h := rad_triangle (a*f) (a*j) (b*g) (b*k)
  rw [rad_smul ha,rad_smul hb] at h
  unfold side; linarith only [h]

theorem Good.mix (r : Rate γ X τ) (h : Good γ X τ f j A) (i : Good γ X τ g k B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Good γ X τ (a*f+b*g) (a*j+b*k) (a*A+b*B) := by
  have hf := add_nonneg (mul_nonneg ha h.fnn) (mul_nonneg hb i.fnn)
  have hj := add_nonneg (mul_nonneg ha h.jnn) (mul_nonneg hb i.jnn)
  have hu : M (a*f+b*g) (a*j+b*k) ≤ a*M f j+b*M g k := by
    rw [M_max hf hj,M_max h.fnn h.jnn,M_max i.fnn i.jnn]
    exact max_le ((side_mix ha hb f g j k).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha) (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      ((side_mix ha hb j k f g).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha) (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)))
  have hm : M f j ∈ Icc (0:ℝ) 1 := ⟨M_nn h.fnn _,h.cap⟩
  have hn : M g k ∈ Icc (0:ℝ) 1 := ⟨M_nn i.fnn _,i.cap⟩
  have ht := convex_Icc (0:ℝ) 1 hm hn ha hb hab
  have hc := (dualGain_concave r.exp).2 hm hn ha hb hab
  simp only [smul_eq_mul] at ht hc
  refine ⟨hf,hj,hu.trans ht.2,?_⟩
  have he := hc.trans (dualGain_antitone r.exp ⟨M_nn hf _,hu.trans ht.2⟩ ht hu)
  linarith only [mul_le_mul_of_nonneg_left he r.pos.le, mul_le_mul_of_nonneg_left h.gain ha,
    mul_le_mul_of_nonneg_left i.gain hb]

theorem Good.weaken (r : Rate γ X τ) (h : Good γ X τ f j A) (hg : 0 ≤ g)
    (hf : g ≤ f) (hB : B ≤ A) : Good γ X τ g j B := by
  have ht := M_mono hg h.jnn hf le_rfl
  exact ⟨hg,h.jnn,ht.trans h.cap,hB.trans (h.gain.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (dualGain_antitone r.exp ⟨M_nn hg _,ht.trans h.cap⟩
      ⟨M_nn h.fnn _,h.cap⟩ ht) r.pos.le) _))⟩

theorem between {l t u : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ a*l+b*u=t := by
  rcases (hl.trans hu).eq_or_lt with he|hp
  · exact ⟨1,0,zero_le_one,le_rfl,by ring,by linarith⟩
  have hd := sub_pos.mpr hp
  refine ⟨(u-t)/(u-l),(t-l)/(u-l),div_nonneg (sub_nonneg.mpr hu) hd.le,
    div_nonneg (sub_nonneg.mpr hl) hd.le,?_,?_⟩ <;> field_simp <;> ring

def Top (τ J A : ℝ) := if τ = 0 then J else min J (A/τ)
def Edge (γ X τ J f A : ℝ) := Good γ X τ f 0 A ∧ Good γ X τ f (Top τ J A) A
variable {J : ℝ}
theorem Edge.fill (r : Rate γ X τ) (h : Edge γ X τ J f A) (hj : 0 ≤ j)
    (hJ : j ≤ J) (ha : τ*j ≤ A) : Good γ X τ f j A := by
  have htop : j ≤ Top τ J A := by
    unfold Top; split
    · exact hJ
    · exact le_min hJ ((le_div_iff₀ (lt_of_le_of_ne r.nn (Ne.symm ‹τ ≠ 0›))).2 (by rwa [mul_comm]))
  obtain ⟨a,b,ha,hb,hab,he⟩ := between hj htop
  have hh := h.1.mix r h.2 ha hb hab
  rwa [he,← add_mul,← add_mul,hab,one_mul,one_mul] at hh

def Line (F : ℝ → ℝ) (l u : ℝ) := ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
  F (a*l+b*u) = a*F l+b*F u

theorem Edge.line {F : ℝ → ℝ} {l u t : ℝ} (r : Rate γ X τ)
    (h : Edge γ X τ J (F l) l) (i : Edge γ X τ J (F u) u)
    (hf : Line F l u) (hj : Line (Top τ J) l u) (hl : l ≤ t) (hu : t ≤ u) :
    Edge γ X τ J (F t) t := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := between hl hu
  rw [hf a b ha hb hab]; constructor
  · simpa only [mul_zero,add_zero] using h.1.mix r i.1 ha hb hab
  · rw [hj a b ha hb hab]; exact h.2.mix r i.2 ha hb hab

def F (q v d k A : ℝ) := min (q-A/k) ((v-1.001*(A/k))/d)
def bend (q v d k : ℝ) := k*((v-d*q)/(1.001-d))
def Outside (l u c : ℝ) := u ≤ c ∨ c ≤ l
variable {l u t q v : ℝ}
theorem splitAt {R : ℝ → Prop} (hl : l ≤ t) (hu : t ≤ u) (h : R l) (i : R u)
    (c : ℝ) (hc : l < c → c < u → R c)
    (step : ∀ x y, l ≤ x → x ≤ t → t ≤ y → y ≤ u → R x → R y → Outside x y c → R t) : R t := by
  rcases le_or_gt c l with he|hx
  · exact step l u le_rfl hl hu le_rfl h i (.inr he)
  rcases le_or_gt u c with he|hy
  · exact step l u le_rfl hl hu le_rfl h i (.inl he)
  rcases le_total t c with he|he
  · exact step l c le_rfl hl he hy.le h (hc hx hy) (.inl le_rfl)
  · exact step c u hx.le he hu le_rfl (hc hx hy) i (.inr le_rfl)

theorem line_of_eq {G H : ℝ → ℝ} (h : ∀ x, l ≤ x → x ≤ u → G x = H x)
    (hu : l ≤ u) (hh : Line H l u) : Line G l u := by
  intro a b ha hb hab
  have hl : l ≤ a*l+b*u := by nlinarith only [mul_le_mul_of_nonneg_left hu hb,congrArg (· * l) hab]
  have hr : a*l+b*u ≤ u := by nlinarith only [mul_le_mul_of_nonneg_left hu ha,congrArg (· * u) hab]
  rw [h _ hl hr,h _ le_rfl hu,h _ hu le_rfl,hh a b ha hb hab]

theorem top_line (ht : 0 ≤ τ) (hu : l ≤ u) (hc : Outside l u (τ*J)) : Line (Top τ J) l u := by
  rcases ht.eq_or_lt with hz|hp
  · subst τ; intro a b _ _ hab; simp only [Top,ite_true,← add_mul,hab,one_mul]
  rcases hc with h|h
  · apply line_of_eq (H := fun x => x/τ) _ hu
    · intro a b _ _ _; ring
    · intro x _ hx; rw [Top,ite_eq_right hp.ne',min_eq_right ((div_le_iff₀ hp).2 (by rw [mul_comm];exact hx.trans h))]
  · apply line_of_eq (H := fun _ => J) _ hu
    · intro a b _ _ hab; rw [← add_mul,hab,one_mul]
    · intro x hx _; rw [Top,ite_eq_right hp.ne',min_eq_left ((le_div_iff₀ hp).2 (by rw [mul_comm];exact h.trans hx))]

variable {d : ℝ}
theorem F_line (hd : 0 < d) (hd1 : d < 1.001) (hk : 0 < k) (hu : l ≤ u)
    (hc : Outside l u (bend q v d k)) : Line (F q v d k) l u := by
  have he (x : ℝ) : x ≤ bend q v d k ↔ q-x/k ≤ (v-1.001*(x/k))/d := by
    rw [bend,← div_le_iff₀' hk,le_div_iff₀ (sub_pos.mpr hd1),le_div_iff₀ hd]
    constructor <;> intro h <;> linarith only [h]
  rcases hc with h|h
  · apply line_of_eq (H := fun x => q-x/k) _ hu
    · intro a b _ _ hab; linear_combination -q * hab
    · intro x _ hx; rw [F,min_eq_left ((he x).mp (hx.trans h))]
  · apply line_of_eq (H := fun x => (v-1.001*(x/k))/d) _ hu
    · intro a b _ _ hab; linear_combination -(v/d) * hab
    · intro x hx _
      rw [F,min_eq_right]
      have hle := h.trans hx
      rw [bend,← le_div_iff₀' hk,div_le_iff₀ (sub_pos.mpr hd1)] at hle
      rw [div_le_iff₀ hd]; linarith only [hle]

def Strip (γ X τ J q v d k l u : ℝ) : Prop :=
  let E := fun A => Edge γ X τ J (F q v d k A) A
  E l ∧ E u ∧ (l < bend q v d k → bend q v d k < u → E (bend q v d k)) ∧
    (l < τ*J → τ*J < u → E (τ*J))

theorem Strip.edge (r : Rate γ X τ) (s : Strip γ X τ J q v d k l u)
    (hd : 0 < d) (hd1 : d < 1.001) (hk : 0 < k) (hl : l ≤ t) (hu : t ≤ u) :
    Edge γ X τ J (F q v d k t) t := by
  refine splitAt (R := fun A => Edge γ X τ J (F q v d k A) A) hl hu s.1 s.2.1
    (bend q v d k) s.2.2.1 ?_
  intro x y hxl hxt hty hyu ex ey hxy
  refine splitAt (R := fun A => Edge γ X τ J (F q v d k A) A) hxt hty ex ey (τ*J)
    (fun h i => s.2.2.2 (hxl.trans_lt h) (i.trans_le hyu)) ?_
  intro a b hxa hat htb hby ea eb hab
  exact Edge.line r ea eb (F_line hd hd1 hk (hat.trans htb)
    (hxy.imp (hby.trans ·) (·.trans hxa))) (top_line r.nn (hat.trans htb) hab) hat htb

end JointEntropy.PentCredit
