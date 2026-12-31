/-
SPDX-License-Identifier: Apache-2.0
The two transferred cells are exactly covered by the new 0-message.
Developed with OpenAI Codex.
-/
import Balance

open Finset PI8AProofPI8Reduction
open scoped Classical
namespace DeskLift
noncomputable section
variable {X : Type} [Fintype X]

def refund (s : Y (Option X)) (a : F X) (j : X) (x : ℝ) (m : Y X) : ℝ :=
  if m = anchor a j then reward s (ext false a) x else 0

theorem refund_nonneg (s : Y (Option X)) (a : F X) (j : X) {x : ℝ} (nx : 0 ≤ x) (m : Y X) :
    0 ≤ refund s a j x m := by
  unfold refund
  split
  · exact reward_nonneg _ _ nx
  · exact le_rfl

theorem refund_total (s : Y (Option X)) (a : F X) (j : X) {x : ℝ} (nx : 0 ≤ x)
    (D : Finset (Y X)) : (∑ m ∈ D, refund s a j x m) ≤ reward s (ext false a) x := by
  unfold refund
  rw [sum_ite_eq']
  split
  · exact le_rfl
  · exact reward_nonneg _ _ nx

omit [Fintype X] in
theorem zero_fits {s : Y (Option X)} {g : F X} (none1 : (none,true) ∉ s)
    (hf : fits (pull s) g) : fits s (ext false g) := by
  apply ext_fits hf
  intro d hd
  cases d
  · rfl
  · exact (none1 hd).elim

theorem old_without_bit {w : Tab X} {s : Y (Option X)}
    (a b : F X) (j : X) (x y : ℝ)
    (nn : ∀ m g, 0 ≤ w m g) (none1 : (none,true) ∉ s) (none0 : (none,false) ∉ s)
    (m : Y X) :
    mass (w m) (pull s) ≤ mass (balanced w a b j x y (old m)) s := by
  rw [balanced_old,tilt_mass]
  refine sum_le_sum ?_
  intro g _
  by_cases hf : fits (pull s) g
  · have h : fits s (ext (chosen a b j m g) g) := by
      apply ext_fits hf
      rintro (_|_) hd
      · exact (none0 hd).elim
      · exact (none1 hd).elim
    rw [ite_eq_left hf, ite_eq_left h]
  · rw [ite_eq_right hf]
    split <;> first | exact nn _ _ | exact le_rfl

set_option maxHeartbeats 600000 in
theorem pay_row {w : Tab X} {a b : F X} {j : X} {x y : ℝ} {s : Y (Option X)}
    (nn : ∀ m g, 0 ≤ w m g) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ax : w (anchor a j) a = x) (by' : w (anchor b j) b = y)
    (none1 : (none,true) ∉ s) (m : Y X) :
    mass (w m) (pull s) ≤ mass (balanced w a b j x y (old m)) s +
      refund s a j x m + refund s b j y m := by
  rw [balanced_old,tilt_mass]
  let r (v : F X) (z : ℝ) (g : F X) := if g = v then refund s v j z m else 0
  have er (v : F X) (z : ℝ) : refund s v j z m = ∑ g, r v z g := by
    unfold r
    rw [sum_ite_eq']
    simp
  rw [er a x, er b y, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro g _
  have rn (v : F X) (z : ℝ) (nz : 0 ≤ z) : 0 ≤ r v z g := by
    unfold r
    split
    · exact refund_nonneg _ _ _ nz _
    · exact le_rfl
  let p := if fits s (ext (chosen a b j m g) g) then w m g else 0
  have np : 0 ≤ p := by unfold p; split <;> first | exact nn _ _ | exact le_rfl
  by_cases hf : fits (pull s) g
  · rw [ite_eq_left hf]
    have sub := zero_fits none1 hf
    have charge (v : F X) (z : ℝ) (h : w (anchor v j) v = z)
        (e : m = anchor v j ∧ g = v) : w m g = r v z g := by
      have hv : fits s (ext false v) := e.2 ▸ sub
      simp only [e.1,e.2,h,r,refund,reward,ite_eq_left hv,ite_true]
    by_cases ha : m = anchor a j ∧ g = a
    · exact le_trans (le_of_eq (charge a x ax ha))
        ((le_add_of_nonneg_left np).trans (le_add_of_nonneg_right (rn b y ny)))
    by_cases hb : m = anchor b j ∧ g = b
    · exact le_trans (le_of_eq (charge b y by' hb))
        (le_add_of_nonneg_left (add_nonneg np (rn a x nx)))
    have h : fits s (ext (chosen a b j m g) g) := by
      rw [chosen, ite_eq_right (not_or.mpr ⟨ha,hb⟩)]
      exact sub
    rw [ite_eq_left h]
    exact (le_add_of_nonneg_right (rn a x nx)).trans (le_add_of_nonneg_right (rn b y ny))
  · rw [ite_eq_right hf]
    exact add_nonneg (add_nonneg np (rn a x nx)) (rn b y ny)

theorem pay_all {w : Tab X} {a b : F X} {j : X} {x y : ℝ} {s : Y (Option X)}
    (nn : ∀ m g, 0 ≤ w m g) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (ax : w (anchor a j) a = x) (by' : w (anchor b j) b = y)
    (none1 : (none,true) ∉ s) (D : Finset (Y X)) :
    (∑ m ∈ D, mass (w m) (pull s)) ≤
      (∑ m ∈ D, mass (balanced w a b j x y (old m)) s) +
       mass (balanced w a b j x y (fresh false)) s := by
  have h := sum_le_sum (s:=D) (fun m _ => pay_row nn nx ny ax by' none1 m)
  rw [sum_add_distrib, sum_add_distrib, add_assoc] at h
  apply h.trans
  apply add_le_add le_rfl
  have e : balanced w a b j x y (fresh false) = blend x y (ext false a) (ext false b) := by
    simp [balanced,fresh_ne.symm]
  rw [e,blend_mass]
  exact add_le_add (refund_total _ _ _ nx _) (refund_total _ _ _ ny _)

end
end DeskLift
