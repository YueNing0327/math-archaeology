/-
SPDX-License-Identifier: Apache-2.0
Ray certificates and bounds for two-hidden-layer ReLU networks.
The perturbation estimate is adapted from both upstream BiasRemoval proofs;
the ray criterion and bounds on finite tests below are new in this package.
-/
import Mathlib
import Conjectures.AiFoundations.ReluSortedSectorTransfer
import Conjectures.AiFoundations.ReluBiasRemoval
import Conjectures.ReluMaxWidth.BiasRemoval
import Conjectures.ReluMaxWidth.FirstLayerQuadratic
import Conjectures.ReluMaxWidth.SecondLayerLinear
import Conjectures.ReluMaxWidth.SecondLayerSaturation

noncomputable section
namespace Homogeneous
open Finset
abbrev Vec (n : ℕ) := Fin n → ℝ
structure Net (n p q : ℕ) where
  W : Fin p → Vec n
  a : Vec p
  U : Fin q → Vec p
  b : Vec q
  v : Vec q
  c : ℝ
variable {n p q : ℕ}
def dot (w x : Vec n) := ∑ i, w i * x i
def activate (W : Fin p → Vec n) (a : Vec p) (x : Vec n) : Vec p :=
  fun i => max 0 (dot (W i) x + a i)
def Net.run (f : Net n p q) (x : Vec n) :=
  dot f.v (activate f.U f.b (activate f.W f.a x)) + f.c
def Net.zeroed (f : Net n p q) : Net n p q :=
  { f with a := fun _ => 0, b := fun _ => 0, c := 0 }
def Net.main (f : Net n p q) (x : Vec n) := f.zeroed.run x
def Net.cost (f : Net n p q) :=
  (∑ j, |f.v j| * ((∑ i, |f.U j i| * |f.a i|) + |f.b j|)) + |f.c|
def Wins (x : Vec n) (i : Fin n) := ∀ j, x j ≤ x i
def Exact (g : Vec n → ℝ) := ∀ x, ∃ i, Wins x i ∧ g x = x i
def Fits (g : Vec n → ℝ) (E : ℝ) :=
  ∀ x i, Wins x i → |g x - x i| ≤ E
def Ray (g : Vec n → ℝ) (x : Vec n) :=
  ∀ i, Wins x i → ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, ∃ t : ℝ,
    R < t ∧ 0 < t ∧ |g (t • x) - t*x i| ≤ t*ε

lemma winner (hn : 0 < n) (x : Vec n) : ∃ i, Wins x i := by
  obtain ⟨i,_,h⟩ := Finset.exists_max_image Finset.univ x
    ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  exact ⟨i,fun j => h _ (mem_univ j)⟩

lemma Exact.at_winner {g : Vec n → ℝ} (h : Exact g) {x : Vec n} {i : Fin n}
    (hi : Wins x i) : g x = x i := by
  obtain ⟨j,hj,e⟩ := h x
  exact e.trans (le_antisymm (hi j) (hj i))

lemma clip_bound (u v : ℝ) : |max 0 u - max 0 v| ≤ |u-v| := by
  rcases le_total u 0 with hu|hu <;> rcases le_total v 0 with hv|hv
  · simp only [max_eq_left hu,max_eq_left hv,sub_self,abs_zero,abs_nonneg]
  · rw [max_eq_left hu,max_eq_right hv,zero_sub,abs_neg,abs_of_nonneg hv]
    linarith [neg_le_abs (u-v)]
  · rw [max_eq_right hu,max_eq_left hv,sub_zero,abs_of_nonneg hu]
    linarith [le_abs_self (u-v)]
  · rw [max_eq_right hu,max_eq_right hv]

lemma dot_bound (w x y r : Vec n) (h : ∀ i, |x i-y i| ≤ r i) :
    |dot w x - dot w y| ≤ ∑ i, |w i| * r i := by
  unfold dot
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma activate_bound (W : Fin p → Vec n) (a : Vec p) (x y r : Vec n)
    (h : ∀ i, |x i-y i| ≤ r i) (j : Fin p) :
    |activate W a x j-activate W 0 y j| ≤ (∑ i, |W j i| * r i) + |a j| := by
  refine le_trans (clip_bound _ _) ?_
  simp only [Pi.zero_apply,add_zero]
  rw [add_sub_right_comm]
  exact le_trans (abs_add_le _ _) (add_le_add_left (dot_bound _ _ _ _ h) _)

/-- A bias never changes a ray slope. This is a uniform, weight-only error budget. -/
theorem perturbation (f : Net n p q) (x : Vec n) : |f.run x - f.main x| ≤ f.cost := by
  have h : ∀ i, |activate f.W f.a x i - activate f.W 0 x i| ≤ |f.a i| := by
    intro i
    simpa [activate] using clip_bound (dot (f.W i) x + f.a i) (dot (f.W i) x)
  have h' := activate_bound f.U f.b _ _ _ h
  change |(dot f.v _ + f.c) - (dot f.v (activate f.U 0 (activate f.W 0 x)) + 0)| ≤ _
  rw [add_zero,add_sub_right_comm]
  exact le_trans (abs_add_le _ _) (add_le_add_left (dot_bound _ _ _ _ h') _)

lemma dot_scale (w x : Vec n) (t : ℝ) : dot w (t • x) = t * dot w x := by
  simp only [dot,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma act_scale (W : Fin p → Vec n) (x : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    activate W 0 (t • x) = t • activate W 0 x := by
  funext i
  simp only [activate,Pi.zero_apply,add_zero,Pi.smul_apply,smul_eq_mul,dot_scale]
  rcases le_total 0 (dot (W i) x) with h|h
  · rw [max_eq_right h,max_eq_right (mul_nonneg ht h)]
  · rw [max_eq_left h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht h),mul_zero]

lemma main_scale (f : Net n p q) (x : Vec n) {t : ℝ} (ht : 0 ≤ t) :
    f.main (t • x) = t*f.main x := by
  change dot f.v (activate f.U 0 (activate f.W 0 (t • x))) + 0 =
     t * (dot f.v (activate f.U 0 (activate f.W 0 x)) + 0)
  rw [act_scale _ _ ht,act_scale _ _ ht,dot_scale,add_zero,add_zero]

/-- Pointwise two-sided estimate; the target need not be a maximum here. -/
theorem sandwich (f : Net n p q) (x : Vec n) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |(|f.run (t • x) - t*z| - t*|f.main x-z|)| ≤ f.cost := by
  have h := abs_abs_sub_abs_le_abs_sub (f.run (t • x) - t*z) (f.main (t • x) - t*z)
  rw [sub_sub_sub_cancel_right] at h
  have H := h.trans (perturbation f (t • x))
  rwa [main_scale _ _ ht,← mul_sub,abs_mul,abs_of_nonneg ht] at H

theorem linear_failure (f : Net n p q) (x : Vec n) (z E : ℝ) (hne : f.main x ≠ z)
    {t : ℝ} (ht : 0 ≤ t) (far : (E+f.cost) / |f.main x-z| < t) :
    E < |f.run (t • x) - t*z| := by
  have h := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mp far
  linarith [(abs_le.mp (sandwich f x z ht)).1]

theorem ray_forces (f : Net n p q) (x : Vec n) (r : Ray f.run x) (i : Fin n)
    (hi : Wins x i) : f.main x = x i := by
  by_contra bad
  have h : 0 < |f.main x-x i|/2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr bad))
  obtain ⟨t,ht,ht',hE⟩ := r i hi _ h (f.cost / (|f.main x-x i|/2))
  have step := (div_lt_iff₀ h).mp ht
  linarith [(abs_le.mp (sandwich f x (x i) ht'.le)).1]

theorem fits_of_main (f : Net n p q) (h : Exact f.main) : Fits f.run f.cost := by
  intro x i hi
  simpa only [h.at_winner hi] using perturbation f x

theorem rays_of_fits (f : Net n p q) {E : ℝ} (h : Fits f.run E) (x : Vec n) :
    Ray f.run x := by
  intro i hi ε hε R
  let t := max (max R 0) (E/ε)+1
  have hr : R < t := by
    exact lt_add_of_le_of_pos ((le_max_left R 0).trans (le_max_left _ _)) zero_lt_one
  have ht : 0 < t := by
    exact lt_add_of_le_of_pos ((le_max_right R 0).trans (le_max_left _ _)) zero_lt_one
  have he : E/ε < t := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨t,hr,ht,le_trans ?_ ((div_lt_iff₀ hε).mp he).le⟩
  exact h (t • x) i (fun j => mul_le_mul_of_nonneg_left (hi j) ht.le)

theorem main_iff_rays (f : Net n p q) (hn : 0 < n) :
    Exact f.main ↔ ∀ x, Ray f.run x := by
  constructor
  · exact fun h => rays_of_fits f (fits_of_main f h)
  · intro h x
    obtain ⟨i,hi⟩ := winner hn x
    exact ⟨i,hi,ray_forces f x (h x) i hi⟩

theorem main_iff_bounded (f : Net n p q) (hn : 0 < n) :
    Exact f.main ↔ ∃ E : ℝ, Fits f.run E :=
  ⟨fun h => ⟨_,fits_of_main f h⟩,fun ⟨_,h⟩ => (main_iff_rays f hn).mpr (rays_of_fits f h)⟩

theorem sorted_iff (f : Net n p q) (hn : 0 < n)
    (perm : ∀ x, ∀ σ : Equiv.Perm (Fin n), f.main (x ∘ σ) = f.main x) :
    Exact f.main ↔ ∀ x, Monotone x → Ray f.run x := by
  constructor
  · exact fun h x _ => (main_iff_rays f hn).mp h x
  · intro h
    apply Conjectures.AiFoundations.ReluSortedSectorTransfer n hn f.main perm
    intro x hx
    obtain ⟨i,hi⟩ := winner hn x
    exact ⟨i,hi,ray_forces _ _ (h x hx) i hi⟩

def WidthChecks (n p q : ℕ) : Prop :=
  (4 ≤ n → n.choose 2 - 4*n/3 ≤ p) ∧ n+2 ≤ 2*q ∧ (10 ≤ n → n+4 ≤ 2*q)

theorem width (f : Net n p q) (hn : 0 < n) (h : Exact f.main) :
    WidthChecks n p q := by
  have first := Conjectures.ReluMaxWidth.FirstLayerQuadratic
  have second := Conjectures.ReluMaxWidth.SecondLayerLinear
  have sat := Conjectures.ReluMaxWidth.SecondLayerSaturation
  dsimp only at first second sat
  refine ⟨fun hn' => first n p q hn' ?_,second n p q hn ?_,fun hn' => sat n p q hn' ?_⟩
  all_goals exact ⟨f.W,fun _ => 0,f.U,fun _ => 0,f.v,0,h⟩

/-- Symmetry is needed on the leading map only, not on the actual network. -/
theorem sorted_width (f : Net n p q) (hn : 0 < n)
    (perm : ∀ x, ∀ σ : Equiv.Perm (Fin n), f.main (x ∘ σ) = f.main x)
    (h : ∀ x, Monotone x → Ray f.run x) :
    WidthChecks n p q ∧ Fits f.run f.cost := by
  have good := (sorted_iff f hn perm).mpr h
  exact ⟨width f hn good,fits_of_main f good⟩

theorem obstruct (f : Net n p q) (hn : 0 < n) (bad : ¬ WidthChecks n p q) :
    ∃ x i, Wins x i ∧ 0 < |f.main x-x i| ∧
      ∀ E t : ℝ, 0 ≤ t → (E+f.cost)/|f.main x-x i| < t → E < |f.run (t • x)-t*x i| := by
  have h : ¬ Exact f.main := fun h => bad (width f hn h)
  by_contra false'
  apply h
  intro x
  obtain ⟨i,hi⟩ := winner hn x
  refine ⟨i,hi,?_⟩
  by_contra ne
  exact false' ⟨x,i,hi,abs_pos.mpr (sub_ne_zero.mpr ne),fun E _ => linear_failure f x _ E ne⟩

/-- Real type checks against both independently parameterized statements. -/
theorem old_width (f : Net n p q) (h : Exact f.run) : Exact f.main :=
  Conjectures.ReluMaxWidth.BiasRemoval n p q f.W f.a f.U f.b f.v f.c h

theorem old_ai (f : Net n p q) (hn : 2 ≤ n) (h : Exact f.run) : Exact f.main := by
  have e := Conjectures.AiFoundations.ReluBiasRemoval n p q hn f.W f.U f.v f.a f.b f.c h
  simpa only [Exact,Net.main,Net.zeroed,Net.run,dot,activate,add_zero,Wins] using e

end Homogeneous
