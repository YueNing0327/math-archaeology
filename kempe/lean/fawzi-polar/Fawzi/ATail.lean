import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absorbing the whole tail in the square-grid recurrence

The error at a cell may involve *any* later cell, not just its own output.
A backward induction makes the first entry dominate each tail.  The forward
induction then gives the doubly exponential bound, nonvanishing, and a
uniform error estimate for the leading term.
-/

namespace Fawzi.A

def tailMaximum (X : ℕ → ℝ) (i r : ℕ) (hi : i ≤ r) : ℝ :=
  (Finset.Icc i r).sup' (Finset.nonempty_Icc.mpr hi) fun j => |X j|

theorem abs_le_tailMaximum {X : ℕ → ℝ} {i j r : ℕ} (hij : i ≤ j) (hjr : j ≤ r) :
    |X j| ≤ tailMaximum X i r (hij.trans hjr) :=
  Finset.le_sup' (fun k => |X k|) (Finset.mem_Icc.mpr ⟨hij, hjr⟩)

def SquareTail (X : ℕ → ℝ) (r : ℕ) (ε : ℝ) : Prop :=
  ∀ i, ∀ hi : i < r, |X (i + 1) - X i ^ 2 / 2| ≤ ε * tailMaximum X (i + 1) r hi

/-- A relative error at most one half of the output makes that output
nonnegative and within a factor of three of the square. -/
theorem square_step {x y ε : ℝ} (hhalf : ε ≤ 1 / 2)
    (h : |y - x ^ 2 / 2| ≤ ε * |y|) : x ^ 2 / 3 ≤ y ∧ |y| ≤ x ^ 2 := by
  have herr := abs_sub_le_iff.mp (h.trans (mul_le_mul_of_nonneg_right hhalf (abs_nonneg y)))
  have hy : 0 ≤ y := by
    by_contra! hneg
    rw [abs_of_neg hneg] at herr
    linarith [sq_nonneg x]
  rw [abs_of_nonneg hy] at herr ⊢
  constructor <;> linarith

namespace SquareTail

variable {X : ℕ → ℝ} {r : ℕ} {ε : ℝ}

theorem dominates (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) (i : ℕ) (hi : i ≤ r) :
    ∀ j, i ≤ j → j ≤ r → |X j| ≤ |X i| := by
  induction hi using Nat.decreasingInduction with
  | self =>
    intro j hrj hjr
    exact le_of_eq (congrArg (fun k => |X k|) (le_antisymm hjr hrj))
  | of_succ i hir ih =>
    have ht : tailMaximum X (i + 1) r hir ≤ |X (i + 1)| := by
      refine (Finset.sup'_le_iff _ _).mpr ?_
      intro j hj
      exact ih j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hstep := square_step hhalf ((h i hir).trans (mul_le_mul_of_nonneg_left ht hε))
    intro j hij hjr
    rcases hij.eq_or_lt with rfl | hij'
    · exact le_rfl
    · refine (ih j hij' hjr).trans (hstep.2.trans ?_)
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_right (abs_nonneg _) (hsmall i hir.le)

theorem tailMaximum_eq (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) (i : ℕ) (hi : i ≤ r) :
    tailMaximum X i r hi = |X i| := by
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr ?_) (abs_le_tailMaximum le_rfl hi)
  intro j hj
  exact h.dominates hε hhalf hsmall i hi j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

theorem step (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) (i : ℕ) (hi : i < r) :
    X i ^ 2 / 3 ≤ X (i + 1) ∧ |X (i + 1)| ≤ X i ^ 2 := by
  have herr := h i hi
  rw [h.tailMaximum_eq hε hhalf hsmall (i + 1) hi] at herr
  exact square_step hhalf herr

theorem bound (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) (i : ℕ) (hi : i ≤ r) :
    |X i| ≤ |X 0| ^ (2 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ, pow_mul]
    refine (h.step hε hhalf hsmall i hi).2.trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ih (Nat.le_of_succ_le hi)) _

theorem nonzero (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) (hx : X 0 ≠ 0) (i : ℕ) (hi : i ≤ r) :
    X i ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    have hs := sq_pos_of_ne_zero (ih (Nat.le_of_succ_le hi))
    exact ne_of_gt (lt_of_lt_of_le (by linarith : 0 < X i ^ 2 / 3)
      (h.step hε hhalf hsmall i hi).1)

theorem terminal (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) (hx : X 0 ≠ 0) :
    X r ≠ 0 ∧ |X r| ≤ |X 0| ^ (2 ^ r) :=
  ⟨h.nonzero hε hhalf hsmall hx r le_rfl, h.bound hε hhalf hsmall r le_rfl⟩

/-- The ideal recurrence with no errors has the exact closed form
`2 * (x / 2) ^ (2 ^ i)`. -/
theorem ideal_bound (x : ℝ) (i : ℕ) :
    |2 * (x / 2) ^ (2 ^ i)| ≤ |x| ^ (2 ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_one, pow_one, show 2 * (x / 2) = x by ring]
  | succ i ih =>
    rw [Nat.pow_succ, pow_mul, pow_mul,
      show 2 * ((x / 2) ^ (2 ^ i)) ^ 2 = (2 * (x / 2) ^ (2 ^ i)) ^ 2 / 2 by ring]
    have hstep := pow_le_pow_left₀ (abs_nonneg _) ih 2
    rw [sq_abs] at hstep
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
    linarith [sq_nonneg (2 * (x / 2) ^ (2 ^ i))]

/-- Error in the leading term. This bound includes the case of zero input.
No division by a cell and no nonvanishing hypothesis are needed. -/
theorem leading_error (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) (i : ℕ) (hi : i ≤ r) :
    |X i - 2 * (X 0 / 2) ^ (2 ^ i)| ≤ (i : ℝ) * ε * |X 0| ^ (2 ^ i) := by
  induction i with
  | zero =>
    rw [pow_zero, pow_one, show X 0 - 2 * (X 0 / 2) = 0 by ring]
    simp
  | succ i ih =>
    have hi' : i ≤ r := Nat.le_of_succ_le hi
    have hcell := h i hi
    rw [h.tailMaximum_eq hε hhalf hsmall (i + 1) hi] at hcell
    have herr := hcell.trans (mul_le_mul_of_nonneg_left (h.bound hε hhalf hsmall _ hi) hε)
    have hsum := (abs_add_le (X i) (2 * (X 0 / 2) ^ (2 ^ i))).trans
      (add_le_add (h.bound hε hhalf hsmall i hi') (ideal_bound (X 0) i))
    have hdiff := mul_le_mul (ih hi') hsum (abs_nonneg _) ((abs_nonneg _).trans (ih hi'))
    rw [← abs_mul, show (X i - 2 * (X 0 / 2) ^ (2 ^ i)) *
          (X i + 2 * (X 0 / 2) ^ (2 ^ i)) =
          X i ^ 2 - (2 * (X 0 / 2) ^ (2 ^ i)) ^ 2 by ring] at hdiff
    rw [Nat.pow_succ, pow_mul] at herr
    rw [Nat.pow_succ, pow_mul, pow_mul, Nat.cast_succ]
    have h₁ := abs_le.mp herr
    have h₂ := abs_le.mp hdiff
    apply abs_le.mpr
    constructor <;> linarith only [h₁, h₂]

/-- Cost estimate at one input.  Here κ is the coefficient of the *saving*:
3/4 for the four-block pencil and 1 for the one-block pencil. -/
theorem cost (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) {κ u : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1)
    (hu : u = X 0 ^ 2 - κ * X r ^ 2) :
    X 0 ^ 2 - u ≤ |X 0| ^ (2 ^ (r + 1)) ∧ (X 0 ≠ 0 → 0 < X 0 ^ 2 - u) := by
  rw [hu, sub_sub_cancel, Nat.pow_succ, pow_mul]
  constructor
  · refine (mul_le_of_le_one_left (sq_nonneg _) hk').trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.bound hε hhalf hsmall r le_rfl) _
  · intro hx
    exact mul_pos hk (sq_pos_of_ne_zero (h.terminal hε hhalf hsmall hx).1)

/-- Quantitative version of the cost expansion. -/
theorem cost_error (h : SquareTail X r ε) (hε : 0 ≤ ε) (hhalf : ε ≤ 1 / 2)
    (hsmall : ∀ i ≤ r, |X i| ≤ 1) {κ u : ℝ}
    (hu : u = X 0 ^ 2 - κ * X r ^ 2) :
    |X 0 ^ 2 - u - 4 * κ * (X 0 / 2) ^ (2 ^ (r + 1))| ≤
      2 * |κ| * (r : ℝ) * ε * |X 0| ^ (2 ^ (r + 1)) := by
  have herr := h.leading_error hε hhalf hsmall r le_rfl
  have hsum := (abs_add_le (X r) (2 * (X 0 / 2) ^ (2 ^ r))).trans
    (add_le_add (h.bound hε hhalf hsmall r le_rfl) (ideal_bound (X 0) r))
  have hprod := mul_le_mul herr hsum (abs_nonneg _) ((abs_nonneg _).trans herr)
  rw [hu, sub_sub_cancel, Nat.pow_succ, pow_mul, pow_mul, show
      κ * X r ^ 2 - 4 * κ * ((X 0 / 2) ^ (2 ^ r)) ^ 2 =
      κ * ((X r - 2 * (X 0 / 2) ^ (2 ^ r)) * (X r + 2 * (X 0 / 2) ^ (2 ^ r))) by ring,
      abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left hprod (abs_nonneg _)).trans_eq (by ring)

open Filter Topology Asymptotics

theorem local_sizes {Y : ℝ → ℕ → ℝ} {δ : ℝ → ℝ}
    (hδ₀ : Tendsto δ (𝓝 0) (𝓝 0))
    (hY : ∀ i ≤ r, Tendsto (fun x => Y x i) (𝓝 0) (𝓝 0)) :
    (∀ᶠ x in 𝓝 (0 : ℝ), δ x ≤ 1 / 2) ∧
    (∀ᶠ x in 𝓝 (0 : ℝ), ∀ i ≤ r, |Y x i| ≤ 1) := by
  constructor
  · exact (hδ₀.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 1 / 2))).mono
      fun _ he => le_of_lt he
  · change ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i ∈ Set.Iic r, |Y x i| ≤ 1
    refine (eventually_all_finite (Set.finite_Iic r)).mpr fun i hi => ?_
    have ha := (hY i hi).abs
    rw [abs_zero] at ha
    exact (ha.eventually (gt_mem_nhds zero_lt_one)).mono fun _ he => le_of_lt he

/-- Local form used by both support comparisons.  All assumptions on the
cells are local, so an inverse parametrization need not be global. -/
theorem eventually_cost {Y : ℝ → ℕ → ℝ} {δ g : ℝ → ℝ} {κ : ℝ}
    (hk : 0 < κ) (hk' : κ ≤ 1)
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), SquareTail (Y x) r (δ x))
    (hδ : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ δ x)
    (hhalf : ∀ᶠ x in 𝓝 (0 : ℝ), δ x ≤ 1 / 2)
    (hsmall : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i ≤ r, |Y x i| ≤ 1)
    (hfirst : ∀ᶠ x in 𝓝 (0 : ℝ), Y x 0 = x)
    (hg : ∀ᶠ x in 𝓝 (0 : ℝ), g x = x ^ 2 - κ * Y x r ^ 2) :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      x ^ 2 - g x ≤ |x| ^ (2 ^ (r + 1)) ∧ (x ≠ 0 → 0 < x ^ 2 - g x) := by
  filter_upwards [h, hδ, hhalf, hsmall, hfirst, hg] with x hx hd he hs hf hcost
  simpa only [hf] using hx.cost hd he hs hk hk' (u := g x) (by rw [hf, hcost])

/-- Version with the hypotheses supplied by a continuous local parametrization:
as x → 0 the cells and the relative tolerance all tend to zero. -/
theorem eventually_cost_of_tendsto {Y : ℝ → ℕ → ℝ} {δ g : ℝ → ℝ} {κ : ℝ}
    (hk : 0 < κ) (hk' : κ ≤ 1)
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), SquareTail (Y x) r (δ x))
    (hδ : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ δ x)
    (hδ₀ : Tendsto δ (𝓝 0) (𝓝 0))
    (hY : ∀ i ≤ r, Tendsto (fun x => Y x i) (𝓝 0) (𝓝 0))
    (hfirst : ∀ᶠ x in 𝓝 (0 : ℝ), Y x 0 = x)
    (hg : ∀ᶠ x in 𝓝 (0 : ℝ), g x = x ^ 2 - κ * Y x r ^ 2) :
    ∀ᶠ x in 𝓝 (0 : ℝ),
      x ^ 2 - g x ≤ |x| ^ (2 ^ (r + 1)) ∧ (x ≠ 0 → 0 < x ^ 2 - g x) := by
  have hs := local_sizes hδ₀ hY
  exact eventually_cost hk hk' h hδ hs.1 hs.2 hfirst hg

/-- The expansion in (5); κ = 3/4 yields the coefficient 3, while κ = 1
in §7 gives 4.  The remainder is little-o in the real topology. -/
theorem cost_expansion {Y : ℝ → ℕ → ℝ} {δ g : ℝ → ℝ} {κ : ℝ}
    (h : ∀ᶠ x in 𝓝 (0 : ℝ), SquareTail (Y x) r (δ x))
    (hδ : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ δ x)
    (hδ₀ : Tendsto δ (𝓝 0) (𝓝 0))
    (hY : ∀ i ≤ r, Tendsto (fun x => Y x i) (𝓝 0) (𝓝 0))
    (hfirst : ∀ᶠ x in 𝓝 (0 : ℝ), Y x 0 = x)
    (hg : ∀ᶠ x in 𝓝 (0 : ℝ), g x = x ^ 2 - κ * Y x r ^ 2) :
    (fun x => x ^ 2 - g x - 4 * κ * (x / 2) ^ (2 ^ (r + 1)))
      =o[𝓝 0] (fun x : ℝ => |x| ^ (2 ^ (r + 1))) := by
  have hs := local_sizes hδ₀ hY
  have hlim : Tendsto (fun x => 2 * |κ| * (r : ℝ) * δ x) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * |κ| * (r : ℝ))).mul hδ₀
  refine IsLittleO.of_bound ?_
  intro c hc
  filter_upwards [h, hδ, hs.1, hs.2, hfirst, hg, hlim.eventually (gt_mem_nhds hc)]
    with x hx hd he hsm hf hcost hl
  have herr := hx.cost_error hd he hsm (κ := κ) (u := g x) (by rw [hf, hcost])
  rw [hf] at herr
  simp only [Real.norm_eq_abs, abs_pow, abs_abs]
  exact herr.trans (mul_le_mul_of_nonneg_right (le_of_lt hl) (pow_nonneg (abs_nonneg _) _))

end SquareTail

end Fawzi.A
