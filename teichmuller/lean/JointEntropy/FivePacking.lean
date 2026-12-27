import JointEntropy.FiveJump
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Four-point packing on the fixed exceptional cycle (five.md §4)

The only analytic inputs are the four row bounds (8), nonnegativity and
concavity. We construct feasible right intervals directly, without assuming
that the first feasible point exists. All angles below are indexed by the
**target** of the edge. The parent cycle and its ordering are fixed.
-/

noncomputable section
namespace JointEntropy.Five
open Set

/-- The four payments in (8) for a single row. -/
structure Credit (b : ℝ) (R : ℝ → ℝ) : Prop where
  mem : b ∈ Icc (0:ℝ) 1
  nonneg : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ R t
  concave : ConcaveOn ℝ (Icc 0 1) R
  base : 0.85*b ≤ R 0
  high : 0.79 ≤ b → 0.883 ≤ R 0
  middle : b ∈ Icc (0.36:ℝ) 0.61 →
    0.882*(1-(1.001-b)/0.641) ≤ R ((1.001-b)/0.641)
  last : b ∈ Icc (0.61:ℝ) 0.79 → b-0.118 ≤ R ((1.001-b)/0.883)

variable {z b c d r s : ℝ} {R S : ℝ → ℝ}

private theorem chord (h : Credit b R) (hr : r ∈ Icc (0:ℝ) 1) :
    R 0 * (1-r) ≤ R r := by
  have h0 := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hc := h.concave.2 h0 h1 (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
  linarith only [hc, mul_nonneg hr.1 (h.nonneg _ h1)]

private theorem base_chord (h : Credit b R) (hr : r ∈ Icc (0:ℝ) 1) :
    0.85*b*(1-r) ≤ R r :=
  (mul_le_mul_of_nonneg_right h.base (sub_nonneg.mpr hr.2)).trans (chord h hr)

private def feasible (z : ℝ) (R : ℝ → ℝ) (t : ℝ) : Prop :=
  z ≤ 0.118 + 0.883*t + R t

private theorem tail (hz : z ≤ 1) (h : Credit b R) (hr : r ∈ Icc (0:ℝ) 1)
    (hf : feasible z R r) {t : ℝ} (ht : t ∈ Icc r 1) : feasible z R t := by
  have hc : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => 0.118 + 0.883*x + R x) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    have he := h.concave.2 hx hy hu hv huv
    simp only [smul_eq_mul] at he ⊢
    linarith only [huv, he]
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  exact (le_min hf (show z ≤ 0.118 + 0.883*1 + R 1 by linarith only [hz, h.nonneg _ h1])).trans
    (hc.min_le_of_mem_Icc hr h1 ht)

/-- Useful information about any nonzero threshold we select. -/
private structure Active (z b r : ℝ) : Prop where
  gap : 0.118 + 0.85*b < z
  bound : r ≤ (z-0.118-0.85*b)/(0.883-0.85*b)
  rough : r ≤ (z-0.118)/0.883
  small : b < 0.79
  last : 0.61 ≤ b → r ≤ (1.001-b)/0.883

private structure Threshold (z b : ℝ) (R : ℝ → ℝ) (r : ℝ) : Prop where
  mem : r ∈ Icc (0:ℝ) 1
  covers : ∀ t ∈ Icc r 1, feasible z R t
  active : 0 < r → Active z b r

private theorem exists_threshold (hz : z ≤ 1) (h : Credit b R) :
    ∃ r, Threshold z b R r := by
  have free (h0 : z ≤ 0.118 + R 0) : ∃ r, Threshold z b R r := by
    refine ⟨0, left_mem_Icc.mpr zero_le_one, fun _ ht => tail hz h
      (left_mem_Icc.mpr zero_le_one) ?_ ht, fun h' => False.elim (lt_irrefl _ h')⟩
    simpa [feasible] using h0
  rcases le_or_gt z (0.118 + 0.85*b) with hgap | hgap
  · exact free (by linarith only [hgap, h.base])
  rcases le_or_gt 0.79 b with hb | hb
  · exact free (by linarith only [hz, h.high hb])
  let D := 0.883 - 0.85*b
  let t := (z-0.118-0.85*b)/D
  have hd : 0 < D := by dsimp [D]; linarith only [hb]
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith only [hgap]) hd.le, (div_le_iff₀ hd).mpr
      (by dsimp [D]; linarith only [hz])⟩
  have he : t * (0.883 - 0.85*b) = z - 0.118 - 0.85*b := div_mul_cancel₀ _ hd.ne'
  have ht' : feasible z R t := by
    unfold feasible
    linarith only [he, base_chord h ht]
  have ht'' : t ≤ (z-0.118)/0.883 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 0.883)).mpr
    linarith only [he, mul_nonneg h.mem.1 (sub_nonneg.mpr ht.2)]
  suffices ∃ r, r ∈ Icc (0:ℝ) 1 ∧ feasible z R r ∧ r ≤ t ∧
      (0.61 ≤ b → r ≤ (1.001-b)/0.883) by
    obtain ⟨r, hr, hr', hrt, hlast⟩ := this
    exact ⟨r, hr, fun _ h' => tail hz h hr hr' h',
      fun _ => ⟨hgap, hrt, hrt.trans ht'', hb, hlast⟩⟩
  rcases lt_or_ge b 0.61 with hm | hm
  · exact ⟨t, ht, ht', le_rfl, fun h' => False.elim (hm.not_ge h')⟩
  rcases le_total t ((1.001-b)/0.883) with h' | h'
  · exact ⟨t, ht, ht', le_rfl, fun _ => h'⟩
  refine ⟨(1.001-b)/0.883, ⟨div_nonneg (by linarith only [hb]) (by norm_num), h'.trans ht.2⟩, ?_, h', fun _ => le_rfl⟩
  unfold feasible
  rw [mul_div_cancel₀ _ (by norm_num : (0.883:ℝ) ≠ 0)]
  linarith only [hz, h.last ⟨hm, hb.le⟩]

/-- The second inequality in (10). After clearing the positive denominator
the AM–GM difference is a square. -/
theorem conflict_envelope (hz : z ≤ 1) (hb : b ≤ 1) :
    (z-0.118-0.85*b)/(0.883-0.85*b) + (b-0.118)/0.883 ≤
      1+1/0.85-0.118/0.883 - 2*Real.sqrt ((1.001-z)/(0.883*0.85)) := by
  let t := Real.sqrt ((1.001-z)/(0.883*0.85))
  have ht : t^2*(0.883*0.85) = 1.001-z := by
    unfold t
    rw [Real.sq_sqrt (div_nonneg (by linarith only [hz]) (by norm_num)),
      div_mul_cancel₀ _ (by norm_num)]
  have hd : (0:ℝ) < 0.883-0.85*b := by linarith only [hb]
  have h₁ : (0:ℝ) < 0.883 := by norm_num
  have h₂ : (0:ℝ) < 0.85 := by norm_num
  change _ ≤ 1+1/0.85-0.118/0.883-2*t
  field_simp
  linarith only [ht, sq_nonneg (0.883-0.85*b-0.883*0.85*t)]

/-- Numerical separation of the square-root envelope from one when z ≤ .79.
The positive squared margin is exact, not a floating-point check. -/
theorem conflict_margin :
    4*((1.001-0.79)/(0.883*0.85)) - (1/0.85-0.118/0.883)^2 =
      (8337964/225330121 : ℝ) := by norm_num

theorem conflict_forces_large (hz : z ≤ 1) (hb : b ≤ 1)
    (h : 1 < (z-0.118-0.85*b)/(0.883-0.85*b) + (b-0.118)/0.883) :
    0.79 < z := by
  have he := h.trans_le (conflict_envelope hz hb)
  by_contra! hz'
  have hs := Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (sub_le_sub_left hz' (1.001:ℝ))
      (by norm_num : (0:ℝ) ≤ 0.883*0.85))
  have hm := Real.le_sqrt (by norm_num : (0:ℝ) ≤ (1/0.85-0.118/0.883)/2)
    (by norm_num : (0:ℝ) ≤ (1.001-0.79)/(0.883*0.85))
  have ht := hm.mpr (by linarith only [conflict_margin])
  linarith only [he, hs, ht]

private theorem conflict (hz : z ≤ 1) (hb : b ≤ 1)
    (hr : Threshold z b R r) (hs : Threshold b c S s) (h : 1 < r+s) :
    0.79 < z ∧ b < 0.61 ∧ c < 0.60 := by
  have ha := hr.active (by linarith only [hs.mem.2, h])
  have ha' := hs.active (by linarith only [hr.mem.2, h])
  have hb' : b < 0.61 := by
    by_contra! hh
    have hsum := add_le_add (ha.last hh) ha'.rough
    rw [← add_div, show (1.001-b)+(b-0.118) = 0.883 by ring, div_self (by norm_num)] at hsum
    exact h.not_ge hsum
  exact ⟨conflict_forces_large hz hb (h.trans_le (add_le_add ha.bound ha'.rough)), hb',
    by linarith only [ha'.gap, hb']⟩

/-- Weights (a,o,t) on Aᵢ, Oᵢ, Oᵢ₊₁ respectively. The four second-wall
shares are a+o, t, o, t. Each inequality concerns one incoming angle. -/
structure Fits (z b c d : ℝ) (R S T V : ℝ → ℝ) (a o t : ℝ) : Prop where
  adjacent : 0 ≤ a
  opposite : 0 ≤ o
  next : 0 ≤ t
  total : a+o+t = 1
  first : z ≤ 1.001*(a+o) + 0.118*t + R (a+o)
  second : b ≤ 0.36*a + 0.118*o + 1.001*t + S t
  third : c ≤ 1.001*o + 0.118*t + T o
  fourth : d ≤ 0.118*(a+o) + 1.001*t + V t

variable {T V : ℝ → ℝ}

/-- An incompatible adjacent pair replaces part of Oᵢ by the adjacent
comparison Aᵢ. The replacement has size β-c, never a negative coefficient. -/
theorem adjacent_fit (hb : Credit b R) (hc : Credit c S)
    (hd : Credit d T) (hz : Credit z V)
    (hz' : 0.79 < z) (hb' : b < 0.61) (hc' : c < 0.60) :
    let t := max (b-0.36) 0 / 0.641
    Fits z b c d R S T V (1-t-c) c t := by
  intro t
  have ht : 0 ≤ t := div_nonneg (le_max_right _ _) (by norm_num)
  have hte : t*0.641 = max (b-0.36) 0 :=
    div_mul_cancel₀ _ (by norm_num : (0.641:ℝ) ≠ 0)
  have htb : b ≤ 0.36 + 0.641*t := by
    linarith only [hte, le_max_left (b-0.36) (0:ℝ)]
  have ht1 : t < 0.40 := by
    have h : max (b-0.36) 0 < 0.25 := max_lt (by linarith only [hb']) (by norm_num)
    linarith only [h, hte]
  have htm : t ∈ Icc (0:ℝ) 1 := ⟨ht, by linarith only [ht1]⟩
  refine ⟨by linarith only [ht1, hc'], hc.mem.1, ht, by ring, ?_, ?_, ?_, ?_⟩
  · rw [sub_add_cancel]
    rcases le_or_gt b 0.36 with he | he
    · rw [max_eq_right (sub_nonpos.mpr he)] at hte
      rw [show t = 0 by linarith only [hte], sub_zero]
      linarith only [hz.mem.2, hb.nonneg 1 (right_mem_Icc.mpr zero_le_one)]
    · rw [max_eq_left (sub_nonneg.mpr he.le)] at hte
      have heq : 1-t = (1.001-b)/0.641 := (eq_div_iff (by norm_num)).mpr
        (by linarith only [hte])
      have hcR := hb.middle ⟨he.le, hb'.le⟩
      rw [← heq] at hcR
      linarith only [hz.mem.2, hcR, ht1]
  · have hm : 0.242 ≤ 0.85*(1-t) := by linarith only [ht1]
    linarith only [htb, base_chord hc htm, mul_le_mul_of_nonneg_right hm hc.mem.1]
  · linarith only [hd.nonneg c hc.mem, ht, hc.mem.1]
  · have h := (mul_le_mul_of_nonneg_right (hz.high hz'.le)
      (sub_nonneg.mpr htm.2)).trans (chord hz htm)
    linarith only [h, hd.mem.2]

private theorem opposite_fit {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y = 1)
    (hz : feasible z R x) (hb : feasible b S y) (hc : feasible c T x)
    (hd : feasible d V y) : Fits z b c d R S T V 0 x y := by
  unfold feasible at hz hb hc hd
  refine ⟨le_rfl, hx, hy, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [zero_add]; linarith only [hxy, hz]
  · linarith only [hxy, hb]
  · linarith only [hxy, hc]
  · linarith only [hxy, hd]

variable {u : Fin 4 → ℝ} {R₄ : Fin 4 → ℝ → ℝ}

/-- The four simultaneous payment inequalities (9), in a cyclic ordering
starting at i. The first demand comes from the edge i-1 → i. -/
theorem four_fit (h : ∀ i, Credit (u i) (R₄ i)) :
    ∃ (i : Fin 4) (a o t : ℝ), Fits (u (i-1)) (u i) (u (i+1)) (u (i+2))
      (R₄ i) (R₄ (i+1)) (R₄ (i+2)) (R₄ (i+3)) a o t := by
  choose r hr using fun i : Fin 4 => exists_threshold (h (i-1)).mem.2 (h i)
  by_cases hh : ∃ i, 1 < r i + r (i+1)
  · obtain ⟨i, hi⟩ := hh
    have hnext := hr (i+1)
    rw [add_sub_cancel_right] at hnext
    obtain ⟨hz, hb, hc⟩ := conflict (h (i-1)).mem.2 (h i).mem.2 (hr i) hnext hi
    have heq : i + 3 = i - 1 := by fin_cases i <;> decide
    rw [← heq] at hz
    refine ⟨i, 1 - max (u i - 0.36) 0 / 0.641 - u (i+1), u (i+1),
      max (u i - 0.36) 0 / 0.641, ?_⟩
    rw [← heq]
    exact adjacent_fit (h i) (h (i+1)) (h (i+2)) (h (i+3)) hz hb hc
  push Not at hh
  let x := max (r 0) (r 2)
  have hx0 : r 0 ≤ x := le_max_left _ _
  have hx2 : r 2 ≤ x := le_max_right _ _
  have hx : 0 ≤ x := (hr 0).mem.1.trans hx0
  have hx' : x ≤ 1 := max_le (hr 0).mem.2 (hr 2).mem.2
  have he1 : r 1 ≤ 1-x := by
    rw [le_sub_comm]
    exact max_le (by linarith only [show r 0+r 1 ≤ 1 from hh 0])
      (by linarith only [show r 1+r 2 ≤ 1 from hh 1])
  have he3 : r 3 ≤ 1-x := by
    rw [le_sub_comm]
    exact max_le (by linarith only [show r 3+r 0 ≤ 1 from hh 3])
      (by linarith only [show r 2+r 3 ≤ 1 from hh 2])
  exact ⟨0, 0, x, 1-x, opposite_fit hx (sub_nonneg.mpr hx') (by ring)
    ((hr 0).covers _ ⟨hx0, hx'⟩) ((hr 1).covers _ ⟨he1, sub_le_self _ hx⟩)
    ((hr 2).covers _ ⟨hx2, hx'⟩) ((hr 3).covers _ ⟨he3, sub_le_self _ hx⟩)⟩

/-- The two input comparisons of the table in §4. X i is the angle on
the incoming edge, C i the wall on the outgoing edge, and P is the *same*
primary projection in each comparison. -/
structure Projection (P : ℝ) (C X : Fin 4 → ℝ) : Prop where
  angles : ∀ i, 0 ≤ X i
  opposite : ∀ i, 1.001*X i + 0.118*X (i+1) + 1.001*X (i+2) + 0.118*X (i+3)
    ≤ P + C i + C (i+2)
  adjacent : ∀ i, 1.001*X i + 0.36*X (i+1) + 0.118*X (i+3) ≤ P + C i

/-- Rotate the index of the full sum, without multiplying the projection. -/
private theorem rotate_four (i : Fin 4) (f : Fin 4 → ℝ) :
    ∑ j, f j = f i + f (i+1) + f (i+2) + f (i+3) := by
  have h := Equiv.sum_comp (Equiv.addLeft i) f
  rw [Fin.sum_univ_four] at h
  simpa only [Equiv.coe_addLeft, add_zero] using h.symm

variable {P : ℝ} {C X : Fin 4 → ℝ}

/-- A single copy of P, not one per vertex. Wall allocations and demands
are returned in the original ordering. -/
theorem four_pack (h : ∀ i, Credit (u i) (R₄ i)) (hP : Projection P C X) :
    ∃ β : Fin 4 → ℝ, (∀ j, β j ∈ Icc (0:ℝ) 1) ∧
      (∑ j, u (j-1) * X j) ≤
        P + (∑ j, β j * C j) + ∑ j, R₄ j (β j) * X j := by
  obtain ⟨i, a, o, t, f⟩ := four_fit h
  let β (j : Fin 4) := if j = i then a+o else if j = i+2 then o else t
  have hβ (j) : β j ∈ Icc (0:ℝ) 1 := by
    unfold β
    split_ifs <;> constructor <;> linarith only [f.adjacent, f.opposite, f.next, f.total]
  refine ⟨β, hβ, ?_⟩
  have hA := mul_le_mul_of_nonneg_left (hP.adjacent i) f.adjacent
  have hO := mul_le_mul_of_nonneg_left (hP.opposite i) f.opposite
  have hO' := mul_le_mul_of_nonneg_left (hP.opposite (i+1)) f.next
  rw [show i+1+1 = i+2 by rw [add_assoc]; rfl,
    show i+1+2 = i+3 by rw [add_assoc]; rfl,
    show i+1+3 = i by fin_cases i <;> decide] at hO'
  have hmain :
      (1.001*(a+o) + 0.118*t)*X i +
      (0.36*a + 0.118*o + 1.001*t)*X (i+1) +
      (1.001*o + 0.118*t)*X (i+2) +
      (0.118*(a+o) + 1.001*t)*X (i+3) ≤
      P + ((a+o)*C i + t*C (i+1) + o*C (i+2) + t*C (i+3)) := by
    linarith only [hA, hO, hO', congrArg (· * P) f.total]
  rw [rotate_four i, rotate_four i (fun j => β j*C j),
    rotate_four i (fun j => R₄ j (β j)*X j)]
  have h0 : β i = a+o := by simp [β]
  have h1 : β (i+1) = t := by unfold β; fin_cases i <;> norm_num
  have h2 : β (i+2) = o := by unfold β; fin_cases i <;> norm_num
  have h3 : β (i+3) = t := by unfold β; fin_cases i <;> norm_num
  rw [h0, h1, h2, h3, add_sub_cancel_right,
      show i+2-1 = i+1 by fin_cases i <;> decide,
      show i+3-1 = i+2 by fin_cases i <;> decide]
  linarith only [hmain,
    mul_le_mul_of_nonneg_right f.first (hP.angles i),
    mul_le_mul_of_nonneg_right f.second (hP.angles (i+1)),
    mul_le_mul_of_nonneg_right f.third (hP.angles (i+2)),
    mul_le_mul_of_nonneg_right f.fourth (hP.angles (i+3))]

variable {α : Type*} {γ : ℝ}

/-- Two tests of five-credit §1, including the capacity hypothesis precisely
in the branch using dualGain. The normalized jump price is k. -/
def RowTest (w : Walls α) (γ c β B : ℝ) : Prop :=
  ∃ T k M : ℝ, 0 < T ∧ 0 < k ∧
    let q := w.Q / T
    let j := w.J / (k*T)
    let x := (c/T) / γ
    q*B ≤ 0.032*k*j ∨
      (M ∈ Icc (0:ℝ) 1 ∧ (∀ e, β*w.Q*w.C e + w.J*w.D e ≤ M*w.Z e) ∧
        q*B ≤ x*dualGain γ M + 0.032*k*j)

/-- The four one-row numerical inputs, not a hypothesis of compatibility
between different rows. -/
structure RowTests (w : Walls α) (γ c qhat : ℝ) : Prop where
  coeff : 0 ≤ c
  hat : qhat ∈ Icc 0 w.Q
  base : RowTest w γ c 0 (0.85 * forwardNeed w.Q w.U qhat)
  high : 0.79 ≤ forwardNeed w.Q w.U qhat → RowTest w γ c 0 0.883
  middle : let b := forwardNeed w.Q w.U qhat
           b ∈ Icc (0.36:ℝ) 0.61 →
           RowTest w γ c ((1.001-b)/0.641) (0.882*(1-(1.001-b)/0.641))
  last : let b := forwardNeed w.Q w.U qhat
         b ∈ Icc (0.61:ℝ) 0.79 → RowTest w γ c ((1.001-b)/0.883) (b-0.118)

theorem RowTests.credit {w : Walls α} {qhat : ℝ} (h : RowTests w γ c qhat)
    (hγ : γ ∈ Ioc (0:ℝ) 1) :
    Credit (forwardNeed w.Q w.U qhat) (w.credit γ c) := by
  have ht {β B : ℝ} (hβ : β ∈ Icc (0:ℝ) 1) (hp : RowTest w γ c β B) :
      B ≤ w.credit γ c β := by
    obtain ⟨T, k, M, hT, hk, htest⟩ := hp
    exact w.credit_of_test (M := M) hγ h.coeff hT hk hβ htest
  obtain ⟨hu0, hu1, hu2⟩ := forwardNeed_bounds w.Upos w.Ule h.hat
  have hu := hu1.trans hu2
  have hzero := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨⟨hu0, hu⟩, w.credit_nonneg hγ h.coeff, w.credit_concave hγ h.coeff,
    ht hzero h.base, fun hb => ht hzero (h.high hb), fun hb => ht ?_ (h.middle hb),
    fun hb => ht ?_ (h.last hb)⟩
  · exact ⟨div_nonneg (by linarith only [hu]) (by norm_num),
      (div_le_iff₀ (by norm_num)).mpr (by linarith only [hb.1])⟩
  · exact ⟨div_nonneg (by linarith only [hu]) (by norm_num),
      (div_le_iff₀ (by norm_num)).mpr (by linarith only [hb.1])⟩

/-- Finite ledger with the common cycle mass U restored. It keeps all
three triangle demands, transfers each surplus exactly once and uses P
only once. The scales γ and the true row coefficients are unchanged. -/
theorem pack_with_jumps {w : Fin 4 → Walls α} {coeff qhat D W : Fin 4 → ℝ}
    {U V₀ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hU : ∀ i, (w i).U = U) (hrows : ∀ i, RowTests (w i) γ (coeff i) (qhat i))
    (hP : Projection P C X) (hD : ∀ i, 0 ≤ D i)
    (htri : ∀ i, 3*V₀ + 1.032 * (D i + X (i+3) + X i) ≤ W i) :
    ∃ β : Fin 4 → ℝ, (∀ i, β i ∈ Icc (0:ℝ) 1) ∧
      (∑ i, (w i).J * (3*V₀ + D i + X (i+3) + X i)) +
      U * (∑ i, forwardNeed (w (i-1)).Q U (qhat (i-1)) * X i) ≤
        (∑ i, (w i).J * W i) + U * (P + ∑ i, β i * C i) +
        ∑ i, coeff i / γ * dualGain γ ((w i).actual (β i)) * X i := by
  have hU0 := (w 0).Upos.trans_eq (hU 0)
  have hc (i) : Credit (forwardNeed (w i).Q U (qhat i)) ((w i).credit γ (coeff i)) :=
    (hU i) ▸ (hrows i).credit hγ
  obtain ⟨β, hβ, hpack⟩ := four_pack hc hP
  refine ⟨β, hβ, ?_⟩
  have h₁ := triangle_transfer_target (fun i => (w i).Jnonneg) hD hP.angles htri
  have h₂ := mul_le_mul_of_nonneg_left hpack hU0.le
  have hscale : U * (∑ i, (w i).credit γ (coeff i) (β i) * X i) =
      (∑ i, coeff i / γ * dualGain γ ((w i).actual (β i)) * X i) +
      ∑ i, 0.032 * (w i).J * X i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Walls.credit, rowCredit, hU]
    have hγ' := hγ.1
    field_simp
  rw [mul_add, hscale] at h₂
  linarith only [h₁, h₂]

/-- Apply the actual second-wall test at the selected bottom sets. L is the
real left-endpoint payment after subtracting the virtual base. The two
walls already used outside H are put back on the debit side. -/
theorem pack_actual {w : Fin 4 → Walls α} {coeff qhat D W L : Fin 4 → ℝ}
    {e : Fin 4 → α} {U V₀ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) 1)
    (hU : ∀ i, (w i).U = U) (hrows : ∀ i, RowTests (w i) γ (coeff i) (qhat i))
    (hP : Projection P (fun i => (w i).C (e i)) X) (hD : ∀ i, 0 ≤ D i)
    (htri : ∀ i, 3*V₀ + 1.032 * (D i + X (i+3) + X i) ≤ W i)
    (hleft : ∀ i m, m ∈ Icc (0:ℝ) 1 →
      m * (w i).Z (e i) + coeff i / γ * dualGain γ m * X i ≤ L i) :
    (∑ i, (w i).J * (3*V₀ + D i + X (i+3) + X i)) +
    U * (∑ i, forwardNeed (w (i-1)).Q U (qhat (i-1)) * X i) +
    (∑ i, (((w i).Q-U) * (w i).C (e i) + (w i).J * (w i).D (e i))) ≤
      (∑ i, (w i).J * W i) + U * P + ∑ i, L i := by
  obtain ⟨β, hβ, hpack⟩ := pack_with_jumps hγ hU hrows hP hD htri
  refine (add_le_add_left hpack _).trans ?_
  have hrest :
      U * (∑ i, β i * (w i).C (e i)) +
      (∑ i, coeff i / γ * dualGain γ ((w i).actual (β i)) * X i) +
      (∑ i, (((w i).Q-U) * (w i).C (e i) + (w i).J * (w i).D (e i))) ≤
      ∑ i, L i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hwall := ((w i).actual_least (hβ i)).1.2 (e i)
    rw [hU] at hwall
    linarith only [hwall, hleft i _ ((w i).actual_mem (hβ i))]
  linarith only [hrest]

end JointEntropy.Five
