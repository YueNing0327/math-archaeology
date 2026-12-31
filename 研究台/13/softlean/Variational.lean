/-
SPDX-License-Identifier: Apache-2.0
One global label law suffices, including the maximum-coordinate endpoint.
Every optimal law is a fixed point. Interior optimal channels have no
additional freedom beyond the choice of an optimal marginal.
-/
import PowerRows

open Finset RankRead RankRead.Law
noncomputable section
namespace SoftPrice.System

variable {C X : Type} [Fintype C] [Fintype X] (s : System C X)

def Covers (q : Law X) := ∀ c, Hits q (s.menu c)

def best (q : Law X) (c : C) : X :=
  ((s.menu c).exists_max_image q.mass (s.available c)).choose

theorem best_legal (q : Law X) : s.legal (s.best q) :=
  fun c => ((s.menu c).exists_max_image q.mass (s.available c)).choose_spec.1

theorem best_max (q : Law X) (c : C) {x : X} (hx : x ∈ s.menu c) :
    q.mass x ≤ q.mass (s.best q c) :=
  ((s.menu c).exists_max_image q.mass (s.available c)).choose_spec.2 _ hx

/-- Restricted ℓ^(1/(1−θ)) norm. At θ=1 this is the maximum coordinate. -/
def rowNorm (θ : ℝ) (q : Law X) (c : C) :=
  if θ = 1 then q.mass (s.best q c) else (powerSum (1-θ) q (s.menu c)) ^ (1-θ)

def score (θ : ℝ) (q : Law X) := s.w.E fun c => -Real.log (s.rowNorm θ q c)

def OptimalLaw (θ : ℝ) (q : Law X) := s.Covers q ∧ s.score θ q = s.price θ

theorem log_norm {θ : ℝ} (hθ : θ < 1) {q : Law X} (hq : s.Covers q) (c : C) :
    -Real.log (s.rowNorm θ q c) = -(1-θ) * Real.log (powerSum (1-θ) q (s.menu c)) := by
  rw [rowNorm,ite_eq_right hθ.ne,Real.log_rpow (powerSum_pos _ (hq c)),neg_mul]

theorem dom_marginal (r : Rows C X) (c : C) : Dominates (s.marginal r) (r c) :=
  fun _ hx => mix_pos (q := r) (s.positive c) hx

theorem covers_marginal {r : Rows C X} (hr : s.allowed r) : s.Covers (s.marginal r) := by
  intro c
  obtain ⟨x,hx⟩ := (r c).positive_atom
  exact ⟨x,hr c x hx,s.dom_marginal r c x hx⟩

theorem mix_cross (θ : ℝ) (r : Rows C X) (q : Law X) :
    s.w.E (fun c => cross (r c) q - (1-θ)*(r c).H) =
      cross (s.marginal r) q - (1-θ)*s.inputNoise r := by
  rw [E_sub,E_mul,inputNoise,cross,marginal,E_mix]
  simp only [cross,E,mul_neg,sum_neg_distrib]

theorem cost_cross (θ : ℝ) (r : Rows C X) :
    s.cost θ r = s.w.E (fun c => cross (r c) (s.marginal r) - (1-θ)*(r c).H) := by
  rw [mix_cross,cross_self,cost]

theorem hard_row (q : Law X) (c : C) {p : Law X} (hp : ∀ x, 0 < p.mass x → x ∈ s.menu c)
    (hd : Dominates q p) : -Real.log (s.rowNorm 1 q c) ≤ cross p q := by
  rw [rowNorm,ite_eq_left rfl,cross]
  exact neg_le_neg ((p.E_mono (g := fun _ => Real.log (q.mass (s.best q c)))
    (fun x hx => Real.log_le_log (hd x hx) (s.best_max _ _ (hp x hx)))).trans (E_const _ _).le)

variable [DecidableEq X]

def power (θ : ℝ) (q : Law X) (hq : s.Covers q) : Rows C X :=
  fun c => powerRow (1-θ) q (s.menu c) (hq c)

def response (θ : ℝ) (q : Law X) (hq : s.Covers q) : Rows C X :=
  if θ = 1 then (fun c => sure (s.best q c)) else s.power θ q hq

theorem power_compare {θ : ℝ} (hθ : θ < 1) {q : Law X} (hq : s.Covers q)
    {r : Rows C X} (hr : s.allowed r) (hd : ∀ c, Dominates q (r c)) (c : C) :
    -Real.log (s.rowNorm θ q c) ≤ cross (r c) q - (1-θ)*(r c).H ∧
    (cross (r c) q - (1-θ)*(r c).H = -Real.log (s.rowNorm θ q c) ↔ r c = s.power θ q hq c) := by
  rw [s.log_norm hθ hq]
  exact row_optimum (sub_pos.mpr hθ) (hq c) (hr c) (hd c)

theorem score_le_cost {θ : ℝ} (hθ : θ ≤ 1) {r : Rows C X} (hr : s.allowed r) :
    s.score θ (s.marginal r) ≤ s.cost θ r := by
  rw [cost_cross]
  refine s.w.E_mono fun c _ => ?_
  rcases hθ.eq_or_lt with rfl|ht
  · rw [sub_self,zero_mul,sub_zero]
    exact s.hard_row _ _ (hr c) (s.dom_marginal r c)
  · exact (s.power_compare ht (s.covers_marginal hr) hr (s.dom_marginal r) c).1

theorem response_allowed (θ : ℝ) {q : Law X} (hq : s.Covers q) :
    s.allowed (s.response θ q hq) := by
  rw [response]
  split
  · exact s.legal_rows (s.best_legal q)
  · exact fun c _ hx => power_allowed _ (hq c) hx

theorem response_dom {θ : ℝ} (hθ : θ ≤ 1) {q : Law X} (hq : s.Covers q) (c : C) :
    Dominates q (s.response θ q hq c) := by
  rcases hθ.eq_or_lt with rfl|ht
  · intro x hx
    by_cases he : s.best q c = x
    · obtain ⟨y,hy,hy'⟩ := hq c
      rw [← he]
      exact hy'.trans_le (s.best_max _ _ hy)
    · simp only [response,ite_true,sure,ite_eq_right he,lt_self_iff_false] at hx
  · rw [response,ite_eq_right ht.ne]
    exact power_dom (sub_pos.mpr ht) (hq c)

theorem response_identity {θ : ℝ} (hθ : θ ≤ 1) {q : Law X} (hq : s.Covers q) :
    s.score θ q = cross (s.marginal (s.response θ q hq)) q -
      (1-θ)*s.inputNoise (s.response θ q hq) := by
  rw [← mix_cross]
  refine s.w.E_congr fun c => ?_
  rcases hθ.eq_or_lt with rfl|ht
  · simp only [response,ite_true,sub_self,zero_mul,sub_zero,cross,sure_E,rowNorm]
  · apply ((s.power_compare ht hq (s.response_allowed θ hq) (s.response_dom ht.le hq) c).2.mpr ?_).symm
    rw [response,ite_eq_right ht.ne]

theorem response_mix_dom {θ : ℝ} (hθ : θ ≤ 1) {q : Law X} (hq : s.Covers q) :
    Dominates q (s.marginal (s.response θ q hq)) := by
  intro x hx
  by_contra h
  apply hx.not_ge
  change (∑ c, s.w.mass c * (s.response θ q hq c).mass x) ≤ 0
  exact sum_nonpos fun c _ => mul_nonpos_of_nonneg_of_nonpos (s.w.nonneg c)
    (le_of_not_gt fun hc => h (s.response_dom hθ hq c x hc))

theorem response_cost_le {θ : ℝ} (hθ : θ ≤ 1) {q : Law X} (hq : s.Covers q) :
    s.cost θ (s.response θ q hq) ≤ s.score θ q := by
  rw [s.response_identity hθ hq,cost]
  exact sub_le_sub (cross_lower (s.response_mix_dom hθ hq)) le_rfl

theorem price_le_score {θ : ℝ} (hθ : θ ≤ 1) {q : Law X} (hq : s.Covers q) :
    s.price θ ≤ s.score θ q :=
  (s.price_le _ (s.response_allowed _ hq)).trans (s.response_cost_le hθ hq)

theorem optimal_marginal {θ : ℝ} (hθ : θ ≤ 1) {r : Rows C X} (hr : s.Optimal θ r) :
    s.OptimalLaw θ (s.marginal r) :=
  ⟨s.covers_marginal hr.1, le_antisymm ((s.score_le_cost hθ hr.1).trans hr.2.le)
    (s.price_le_score hθ (s.covers_marginal hr.1))⟩

/-- Equation (1), including both endpoints. A zero restricted norm is excluded:
it has infinite cost because all record weights are positive. -/
theorem variational {θ : ℝ} (hθ : θ ≤ 1) :
    IsLeast {v : ℝ | ∃ q, s.Covers q ∧ s.score θ q = v} (s.price θ) := by
  obtain ⟨r,hr⟩ := s.attained θ
  have hq := s.optimal_marginal hθ hr
  refine ⟨⟨_,hq.1,hq.2⟩,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact s.price_le_score hθ hq

/-- Every optimal reference reconstructs an optimum with that exact marginal. -/
theorem fixed_point {θ : ℝ} (hθ : θ ≤ 1) {q : Law X} (hq : s.OptimalLaw θ q) :
    s.Optimal θ (s.response θ q hq.1) ∧ s.marginal (s.response θ q hq.1) = q := by
  have hlo := s.price_le θ (s.response_allowed θ hq.1)
  have he := le_antisymm ((s.response_cost_le hθ hq.1).trans hq.2.le) hlo
  refine ⟨⟨s.response_allowed _ hq.1,he⟩,?_⟩
  have h := he.trans (hq.2.symm.trans (s.response_identity hθ hq.1))
  rw [cost] at h
  exact (cross_equal (s.response_mix_dom hθ hq.1)).mp (sub_left_inj.mp h)

/-- Every minimizing channel is the normalized power channel of its own marginal. -/
theorem every_power {θ : ℝ} (hθ : θ < 1) {r : Rows C X} (hr : s.Optimal θ r) :
    r = s.power θ (s.marginal r) (s.covers_marginal hr.1) := by
  let p := s.marginal r
  let a := fun c => cross (r c) p - (1-θ)*(r c).H
  let b := fun c => -Real.log (s.rowNorm θ p c)
  have hc := s.power_compare hθ (s.covers_marginal hr.1) hr.1 (s.dom_marginal r)
  have he : s.w.E a = s.w.E b :=
    (s.cost_cross θ r).symm.trans (hr.2.trans (s.optimal_marginal hθ.le hr).2.symm)
  funext c
  apply (hc c).2.mp
  change a c = b c
  by_contra hne
  have hlt : s.w.E b < s.w.E a := sum_lt_sum
    (fun i _ => mul_le_mul_of_nonneg_left (hc i).1 (s.w.nonneg i))
    ⟨c,mem_univ c,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hc c).1 (Ne.symm hne)) (s.positive c)⟩
  exact hlt.ne he.symm

/-- The price at θ = 1 is the minimum output entropy over legal fixed maps. -/
theorem fixed_endpoint :
    IsLeast {v : ℝ | ∃ f, s.legal f ∧ (s.w.push f).H = v} (s.price 1) := by
  obtain ⟨r,hr⟩ := s.attained 1
  obtain ⟨hq,he⟩ := s.optimal_marginal le_rfl hr
  have h := (s.fixed_point (θ := 1) (q := s.marginal r) le_rfl ⟨hq,he⟩).1.2
  rw [response,ite_eq_left rfl,fixed_cost] at h
  refine ⟨⟨_,s.best_legal _,h⟩,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  rw [← fixed_cost s 1]
  exact s.price_le _ (s.legal_rows hf)

end SoftPrice.System
