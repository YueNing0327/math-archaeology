/-
SPDX-License-Identifier: Apache-2.0
Dual attainment via a bounded normalization. A valid score can be clipped
without lowering its value or invalidating a single assignment.
-/
import Separation

open Finset RankRead RankRead.Law SoftPrice
noncomputable section
namespace DualClock

variable {C : Type} [Fintype C] {n : ℕ} [NeZero n]

theorem entropy_cap (p : Law (Fin n)) : p.H ≤ Real.log n := by
  have hd : Dominates (flat (Fin n)) p := fun _ _ => by
    change 0 < 1 / (Fintype.card (Fin n) : ℝ)
    positivity
  refine (cross_lower hd).trans (le_of_eq ?_)
  simp only [cross,flat,Fintype.card_fin,E_const,one_div,Real.log_inv,neg_neg]

theorem log_card (n : ℕ) [NeZero n] : 0 ≤ Real.log n :=
  Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n))

/-- Scores in this compact box suffice whenever the primal value is nonnegative. -/
def box (w : Law C) (n : ℕ) : Set (Scores C n) :=
  (Set.univ.pi fun c => Set.univ.pi fun _ =>
    Set.Icc (-(Real.log n) / w.mass c) (Real.log n)) ∩
  ⋂ f : C → Fin n, {Y | w.E (fun c => Y c (f c)) ≤ (w.push f).H}

omit [NeZero n] in
theorem compact_box (w : Law C) : IsCompact (box w n) := by
  refine (isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))).inter_right ?_
  exact isClosed_iInter fun f => isClosed_le
    (continuous_finsetSum _ fun c _ => continuous_const.mul
      ((continuous_apply (f c)).comp (continuous_apply c))) continuous_const

omit [NeZero n] in
theorem valid_box {w : Law C} {Y : Scores C n} (h : Y ∈ box w n) : Valid w Y :=
  fun f => Set.mem_iInter.mp h.2 f

theorem zero_box (w : Law C) : (0 : Scores C n) ∈ box w n := by
  refine ⟨fun c _ _ _ => ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (log_card n))
    (w.nonneg c),log_card n⟩,Set.mem_iInter.mpr fun f => ?_⟩
  exact (w.E_const 0).le.trans (w.push f).H_nonneg

end DualClock

namespace RankRead.Model
open DualClock
variable {C : Type} [Fintype C] {n : ℕ} [NeZero n] (m : Model C n)

theorem clip_valid (hw : ∀ c, 0 < m.w.mass c) {Y : Scores C n} (hY : Valid m.w Y)
    (hp : 0 ≤ m.earned Y) : ∃ Z ∈ box m.w n, m.earned Y ≤ m.earned Z := by
  choose f hf hmax using fun c => univ.exists_max_image (Y c) univ_nonempty
  let a := fun c => Y c (f c)
  let b := m.w.E a
  have h₁ : m.earned Y ≤ b := by
    refine m.w.E_mono fun c _ => ?_
    exact ((m.row c).E_mono (g := fun _ => a c) (fun x _ => hmax c x (mem_univ x))).trans
      (E_const _ _).le
  have hb : 0 ≤ b := hp.trans h₁
  have hb' : b ≤ Real.log n := (hY f).trans (entropy_cap _)
  let T := fun c x => Y c x - a c + b
  let Z := fun c x => max (T c x) (b - Real.log n / m.w.mass c)
  have hZ (c x) : Z c x ≤ b := max_le
    (add_le_of_nonpos_left (sub_nonpos.mpr (hmax c x (mem_univ _))))
    (sub_le_self _ (div_nonneg (log_card n) (m.w.nonneg c)))
  have htest : Valid m.w Z := by
    intro g
    by_cases h : ∀ c, Z c (g c) = T c (g c)
    · have he : m.w.E (fun c => Z c (g c)) = m.w.E (fun c => Y c (g c)) := by
        simp only [h,T,E_add,E_sub,E_const,b,sub_add_cancel]
      rw [he]
      exact hY g
    · obtain ⟨c,hc⟩ := not_forall.mp h
      have hcl : Z c (g c) = b - Real.log n / m.w.mass c :=
        (max_choice _ _).resolve_left hc
      have hsum : Real.log n ≤ b - m.w.E (fun i => Z i (g i)) := by
        have hle : m.w.mass c * (b - Z c (g c)) ≤
            ∑ i, m.w.mass i * (b - Z i (g i)) :=
          single_le_sum (f := fun i => m.w.mass i * (b - Z i (g i)))
            (fun i _ => mul_nonneg (m.w.nonneg i) (sub_nonneg.mpr (hZ _ _))) (mem_univ c)
        rw [hcl,sub_sub_cancel,mul_div_cancel₀ _ (hw c).ne'] at hle
        refine hle.trans (le_of_eq ?_)
        change m.w.E (fun i => b - Z i (g i)) = _
        rw [E_sub,E_const]
      exact le_trans (by linarith only [hsum,hb'] : m.w.E (fun c => Z c (g c)) ≤ 0)
        (m.w.push g).H_nonneg
  refine ⟨Z,⟨?_,Set.mem_iInter.mpr htest⟩,?_⟩
  · intro c _ x _
    refine ⟨le_trans ?_ (le_max_right _ _),(hZ _ _).trans hb'⟩
    rw [neg_div]
    linarith only [hb]
  · have he : m.earned T = m.earned Y := by
      unfold earned T
      simp only [E_add,E_sub,E_const,b,sub_add_cancel]
    rw [← he]
    exact m.w.E_mono fun c _ => (m.row c).E_mono fun x _ => le_max_left _ _

variable [DecidableEq C]

/-- The strongest valid finite score equals the full shared-seed optimum.
Both optima are attained, including channels with zeros. -/
theorem exact_score (hw : ∀ c, 0 < m.w.mass c) :
    ∃ Y ∈ box m.w n, Test m.w Y ∧ m.earned Y = m.Hstar := by
  have he : Continuous m.earned :=
    continuous_finsetSum (f := fun c (z : Scores C n) => m.w.mass c * (m.row c).E (z c)) univ
      fun c _ => continuous_const.mul
        (continuous_finsetSum (f := fun x (z : Scores C n) => (m.row c).mass x * z c x) univ
          fun x _ => continuous_const.mul ((continuous_apply x).comp (continuous_apply c)))
  obtain ⟨Y,hY,hm⟩ := (compact_box (n := n) m.w).exists_isMaxOn
    ⟨0,zero_box _⟩ he.continuousOn
  refine ⟨Y,hY,(test_iff _ _).mpr (valid_box hY),
    le_antisymm (m.earned_le (valid_box hY)) ?_⟩
  by_contra! hlt
  obtain ⟨T,hT,hgt⟩ := m.dual_approx hw hlt
  have h0 : m.earned 0 = 0 := by simp [earned,E]
  have hp := h0.ge.trans ((hm (zero_box _)).trans hgt.le)
  obtain ⟨Z,hZ,hz⟩ := m.clip_valid hw hT hp
  exact hgt.not_ge (hz.trans (hm hZ))

end RankRead.Model
