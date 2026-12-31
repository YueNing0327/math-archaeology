/-
SPDX-License-Identifier: Apache-2.0
Fractional list price. Only the record law and legal lists of a RankRead.Model
are fixed: the conditional output distribution is an optimization variable.
-/
import Extrema
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Finset
open scoped Classical
noncomputable section
namespace RankRead
open Law

variable {n : ℕ} {C : Type} [Fintype C]

theorem Law.positive_atom {A : Type} [Fintype A] (p : Law A) : ∃ x, 0 < p.mass x := by
  by_contra h
  have hs : ∑ x, p.mass x ≤ 0 := sum_nonpos fun x _ => le_of_not_gt fun hx => h ⟨x,hx⟩
  rw [p.total] at hs
  exact one_pos.not_ge hs

theorem Law.E_support {A : Type} [Fintype A] (p : Law A) {f g : A → ℝ}
    (h : ∀ x, 0 < p.mass x → f x = g x) : p.E f = p.E g :=
  le_antisymm (p.E_mono fun x hx => (h x hx).le) (p.E_mono fun x hx => (h x hx).ge)

theorem Law.mix_active {p : Law C} {r : C → Law (Fin n)} {x : Fin n}
    (hx : 0 < (p.mix r).mass x) : ∃ c, 0 < (r c).mass x := by
  by_contra h
  exact hx.not_ge (sum_nonpos fun c _ => mul_nonpos_of_nonneg_of_nonpos
    (p.nonneg c) (le_of_not_gt fun hc => h ⟨c,hc⟩))

def supportCost (p : Law (Fin n)) (S : Finset (Fin n)) := ∑ x ∈ S, p.mass x

theorem cost_nonneg (p : Law (Fin n)) (S : Finset (Fin n)) : 0 ≤ supportCost p S :=
  sum_nonneg fun x _ => p.nonneg x

theorem cost_one (p : Law (Fin n)) (S : Finset (Fin n)) : supportCost p S ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun x _ _ => p.nonneg x)).trans p.total.le

theorem atom_le (p : Law (Fin n)) {x : Fin n} {S : Finset (Fin n)} (hx : x ∈ S) :
    p.mass x ≤ supportCost p S := single_le_sum (fun y _ => p.nonneg y) hx

def restrictLaw (p : Law (Fin n)) (S : Finset (Fin n)) (hs : 0 < supportCost p S) :
    Law (Fin n) where
  mass x := if x ∈ S then p.mass x / supportCost p S else 0
  nonneg x := by split; exact div_nonneg (p.nonneg x) hs.le; exact le_rfl
  total := by
    rw [sum_ite_mem, univ_inter]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hs.ne'

theorem log_restrict (q : Law (Fin n)) (S : Finset (Fin n)) (hs : 0 < supportCost q S)
    {x : Fin n} (hx : x ∈ S) (hp : 0 < q.mass x) :
    Real.log ((restrictLaw q S hs).mass x) = Real.log (q.mass x) - Real.log (supportCost q S) := by
  simp only [restrictLaw, ite_eq_left hx, Real.log_div hp.ne' hs.ne']

/-- Place any row distribution on S. The logarithmic cost of restricting q
is the smallest possible divergence from q on this support. -/
theorem log_list (p q : Law (Fin n)) (S : Finset (Fin n)) (hs : 0 < supportCost q S)
    (hf : ∀ x, 0 < p.mass x → x ∈ S) (ha : ∀ x, 0 < p.mass x → 0 < q.mass x) :
    -Real.log (supportCost q S) ≤ -p.E (fun x => Real.log (q.mass x)) - p.H := by
  let r := restrictLaw q S hs
  have h := p.log_score r.mass r.nonneg (fun x hx => by
    simp only [r, restrictLaw, ite_eq_left (hf x hx)]
    exact div_pos (ha x hx) hs)
  have he : p.E (fun x => Real.log (r.mass x)) =
      p.E (fun x => Real.log (q.mass x) - Real.log (supportCost q S)) :=
    p.E_support (fun x hx => log_restrict q S hs (hf x hx) (ha x hx))
  rw [r.total, he, E_sub, E_const] at h
  rw [H]
  linarith only [h]

namespace Model
variable (m : Model C n)

def menu (c : C) := univ.filter (m.allow c)

@[simp] theorem mem_menu (c : C) (x : Fin n) : x ∈ m.menu c ↔ m.allow c x :=
  by simp only [menu, mem_filter, mem_univ, true_and]

theorem menu_ne (c : C) : (m.menu c).Nonempty := by
  obtain ⟨x,hx⟩ := (m.row c).positive_atom
  exact ⟨x,(m.mem_menu c x).mpr (m.good c x hx)⟩

def positive := ∀ c, 0 < m.w.mass c

def allowed (r : C → Law (Fin n)) := ∀ c x, 0 < (r c).mass x → x ∈ m.menu c

def info (r : C → Law (Fin n)) := (m.w.mix r).H - m.w.E (fun c => (r c).H)

def values := {v : ℝ | ∃ r, m.allowed r ∧ m.info r = v}

def F := sInf m.values

def hit (q : Law (Fin n)) (c : C) := supportCost q (m.menu c)

def covers (q : Law (Fin n)) := ∀ c, 0 < m.hit q c

def charge (q : Law (Fin n)) := m.w.E (fun c => -Real.log (m.hit q c))

theorem values_ne : m.values.Nonempty :=
  ⟨_,m.row,(fun c x hx => (m.mem_menu c x).mpr (m.good c x hx)),rfl⟩

theorem flat_covers [NeZero n] : m.covers (flat (Fin n)) := by
  intro c
  obtain ⟨x,hx⟩ := m.menu_ne c
  refine lt_of_lt_of_le ?_ (atom_le _ hx)
  change 0 < 1 / (Fintype.card (Fin n) : ℝ)
  positivity

theorem charge_nonneg (q : Law (Fin n)) : 0 ≤ m.charge q := by
  refine (m.w.E_const 0).symm.le.trans (m.w.E_mono fun c _ => ?_)
  exact neg_nonneg.mpr (Real.log_nonpos (cost_nonneg _ _) (cost_one _ _))

theorem marginal_covers (hw : m.positive) {r : C → Law (Fin n)} (hr : m.allowed r) :
    m.covers (m.w.mix r) := by
  intro c
  obtain ⟨x,hx⟩ := (r c).positive_atom
  exact (mix_pos (q := r) (hw c) hx).trans_le (atom_le _ (hr c x hx))

theorem charge_le_info (hw : m.positive) {r : C → Law (Fin n)} (hr : m.allowed r) :
    m.charge (m.w.mix r) ≤ m.info r := by
  let p := m.w.mix r
  have h : m.charge p ≤ m.w.E (fun c =>
      -(r c).E (fun x => Real.log (p.mass x)) - (r c).H) :=
    m.w.E_mono fun c _ => log_list (r c) p (m.menu c) (m.marginal_covers hw hr c)
      (hr c) (fun _ hx => mix_pos (q := r) (hw c) hx)
  have he : m.w.E (fun c => -(r c).E (fun x => Real.log (p.mass x))) = p.H := by
    unfold H
    rw [show p = m.w.mix r from rfl, E_mix]
    simp only [E, mul_neg, sum_neg_distrib]
  rw [E_sub, he] at h
  exact h

def conditional (q : Law (Fin n)) (hq : m.covers q) (c : C) :=
  restrictLaw q (m.menu c) (hq c)

theorem conditional_allowed {q : Law (Fin n)} (hq : m.covers q) :
    m.allowed (m.conditional q hq) := by
  intro c x hx
  by_contra h
  simp only [conditional, restrictLaw, ite_eq_right h, lt_self_iff_false] at hx

theorem conditional_support {q : Law (Fin n)} (hq : m.covers q) (c : C) (x : Fin n)
    (hx : 0 < (m.conditional q hq c).mass x) : 0 < q.mass x := by
  have hm := m.conditional_allowed hq c x hx
  simp only [conditional, restrictLaw, ite_eq_left hm] at hx
  exact (div_pos_iff_of_pos_right (hq c)).mp hx

theorem conditional_identity {q : Law (Fin n)} (hq : m.covers q) :
    m.charge q = -(m.w.mix (m.conditional q hq)).E (fun x => Real.log (q.mass x)) -
      m.w.E (fun c => (m.conditional q hq c).H) := by
  let r := m.conditional q hq
  have h (c : C) : -Real.log (m.hit q c) =
      -(r c).E (fun x => Real.log (q.mass x)) - (r c).H := by
    have hlog : (r c).E (fun x => Real.log ((r c).mass x)) =
        (r c).E (fun x => Real.log (q.mass x) - Real.log (m.hit q c)) :=
      (r c).E_support fun x hx => log_restrict _ _ (hq c)
        (m.conditional_allowed hq c x hx) (m.conditional_support hq c x hx)
    rw [H, hlog, E_sub, E_const]
    ring
  rw [charge, E_mix]
  simp only [h, r, E, mul_sub, sum_sub_distrib, mul_neg, sum_neg_distrib]

theorem conditional_info_le {q : Law (Fin n)} (hq : m.covers q) :
    m.info (m.conditional q hq) ≤ m.charge q := by
  let r := m.conditional q hq
  let p := m.w.mix r
  have hp (x) (hx : 0 < p.mass x) : 0 < q.mass x := by
    obtain ⟨c,hc⟩ := mix_active (r := r) (p := m.w) hx
    exact m.conditional_support hq c x hc
  have hg := p.log_score q.mass q.nonneg hp
  rw [q.total, sub_self] at hg
  rw [conditional_identity m hq, info]
  exact sub_le_sub (neg_le_neg (sub_nonpos.mp hg)) le_rfl

/-- Use the continuous product to optimize the logarithmic objective at the boundary. -/
def gain (v : Fin n → ℝ) := ∏ c, (∑ x ∈ m.menu c, v x) ^ (m.w.mass c)

theorem gain_pos {q : Law (Fin n)} (hq : m.covers q) : 0 < m.gain q.mass :=
  prod_pos (fun c _ => Real.rpow_pos_of_pos (hq c) _)

theorem charge_gain {q : Law (Fin n)} (hq : m.covers q) :
    m.charge q = -Real.log (m.gain q.mass) := by
  change m.charge q = -Real.log (∏ c,m.hit q c ^ (m.w.mass c))
  rw [Real.log_prod (fun c _ => (Real.rpow_pos_of_pos (hq c) _).ne')]
  simp only [charge, E, mul_neg, sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun c _ => (Real.log_rpow (hq c) _).symm

theorem charge_optimal [NeZero n] (hw : m.positive) :
    ∃ q, m.covers q ∧ ∀ q', m.covers q' → m.charge q ≤ m.charge q' := by
  let K : Set (Fin n → ℝ) :=
    Set.univ.pi (fun _ => Set.Icc 0 1) ∩ {v | ∑ x, v x = 1}
  have hc : IsCompact K :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hK (q : Law (Fin n)) : q.mass ∈ K :=
    ⟨fun x _ => ⟨q.nonneg x, (single_le_sum (fun i _ => q.nonneg i) (mem_univ x)).trans
      q.total.le⟩,q.total⟩
  have hg : Continuous m.gain :=
    continuous_finsetProd _ fun c _ =>
      (continuous_finsetSum _ fun x _ => continuous_apply x).rpow_const
        (fun _ => Or.inr (m.w.nonneg c))
  obtain ⟨v,hv,hm⟩ := hc.exists_isMaxOn ⟨_,hK (flat (Fin n))⟩ hg.continuousOn
  let q : Law (Fin n) := ⟨v,fun x => (hv.1 x (Set.mem_univ _)).1,hv.2⟩
  have hp : 0 < m.gain q.mass := (m.gain_pos m.flat_covers).trans_le (hm (hK _))
  have hq : m.covers q := by
    intro c
    rcases (cost_nonneg q (m.menu c)).eq_or_lt with hz|h
    · apply False.elim
      refine hp.ne' (prod_eq_zero (mem_univ c) ?_)
      change (supportCost q (m.menu c)) ^ (m.w.mass c) = 0
      rw [← hz, Real.zero_rpow (hw c).ne']
    · exact h
  refine ⟨q,hq,fun q' hq' => ?_⟩
  rw [charge_gain m hq, charge_gain m hq']
  exact neg_le_neg (Real.log_le_log (m.gain_pos hq') (hm (hK q')))

theorem F_le_charge (hw : m.positive) {q : Law (Fin n)} (hq : m.covers q) :
    m.F ≤ m.charge q := by
  have hbd : BddBelow m.values := by
    refine ⟨0, ?_⟩
    rintro _ ⟨r,hr,rfl⟩
    exact (m.charge_nonneg _).trans (m.charge_le_info hw hr)
  exact (csInf_le hbd ⟨_,m.conditional_allowed hq,rfl⟩).trans (m.conditional_info_le hq)

/-- Equation (3), with actual optimizers for both problems. -/
theorem equation_three [NeZero n] (hw : m.positive) :
    ∃ q, ∃ hq : m.covers q,
      m.F = m.charge q ∧ (∀ p, m.covers p → m.F ≤ m.charge p) ∧
      m.allowed (m.conditional q hq) ∧ m.info (m.conditional q hq) = m.F := by
  obtain ⟨q,hq,hm⟩ := m.charge_optimal hw
  have h : m.charge q ≤ m.F := by
    apply le_csInf m.values_ne
    rintro _ ⟨r,hr,rfl⟩
    exact (hm _ (m.marginal_covers hw hr)).trans (m.charge_le_info hw hr)
  have h' : m.F ≤ m.info (m.conditional q hq) :=
    (m.F_le_charge hw hq).trans ((hm _ (m.marginal_covers hw (m.conditional_allowed hq))).trans
      (m.charge_le_info hw (m.conditional_allowed hq)))
  exact ⟨q,hq,le_antisymm (m.F_le_charge hw hq) h,fun _ hp => m.F_le_charge hw hp,
    m.conditional_allowed hq,le_antisymm ((m.conditional_info_le hq).trans h) h'⟩

theorem F_nonneg (hw : m.positive) : 0 ≤ m.F := by
  apply le_csInf m.values_ne
  rintro _ ⟨r,hr,rfl⟩
  exact (m.charge_nonneg _).trans (m.charge_le_info hw hr)

theorem F_le_M (hw : m.positive) : m.F ≤ m.M := by
  obtain ⟨f,hf,hM⟩ := m.fixed_attained
  have hs (c) := atom_le (m.w.push f) ((m.mem_menu c _).mpr (hf c))
  have hq : m.covers (m.w.push f) := fun c => (push_pos f (hw c)).trans_le (hs c)
  refine (m.F_le_charge hw hq).trans ?_
  rw [← hM, cost, H, E_push]
  have h := m.w.E_mono (f := fun c => Real.log ((m.w.push f).mass (f c)))
    (g := fun c => Real.log (m.hit (m.w.push f) c))
    (fun c _ => Real.log_le_log (push_pos f (hw c)) (hs c))
  simpa only [charge, E, mul_neg, sum_neg_distrib] using neg_le_neg h

theorem common_of_zero [NeZero n] (hw : m.positive) (hz : m.F = 0) :
    (∃ x, ∀ c, m.allow c x) ∧ m.M = 0 := by
  obtain ⟨q,hq,hF,_⟩ := m.equation_three hw
  obtain ⟨x,hx⟩ := q.positive_atom
  have hcommon (c : C) : m.allow c x := by
    by_contra h
    have hout : x ∉ m.menu c := fun ha => h ((m.mem_menu c x).mp ha)
    have hlt : m.hit q c < 1 := by
      have h' := cost_one q (insert x (m.menu c))
      rw [supportCost, sum_insert hout] at h'
      exact lt_of_lt_of_le (lt_add_of_pos_left _ hx) h'
    have ht : 0 < m.charge q :=
      m.w.E_pos (f := fun a => -Real.log (m.hit q a))
        (fun a => neg_nonneg.mpr (Real.log_nonpos (cost_nonneg _ _) (cost_one _ _)))
        (hw c) (neg_pos.mpr (Real.log_neg (hq c) hlt))
    exact ht.ne' (hF.symm.trans hz)
  refine ⟨⟨x,hcommon⟩,le_antisymm ((m.M_le (f := fun _ => x) hcommon).trans ?_)
    (hz ▸ m.F_le_M hw)⟩
  rw [cost, H, E_push, E_const]
  have h1 : (m.w.push (fun _ => x)).mass x = 1 := by
    simp only [push, ite_true, E_const]
  rw [h1, Real.log_one, neg_zero]

end Model
end RankRead
