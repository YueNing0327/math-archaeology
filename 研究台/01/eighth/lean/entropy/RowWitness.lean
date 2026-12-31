/-
SPDX-License-Identifier: Apache-2.0
Sharpness in the row-only model: the row masses and total entropy are
known, but no other labelled marginal and no energy are imposed.
-/
import EntropyGap

open Real
noncomputable section
namespace EntropyGap

theorem cap_strict : 4*Real.log (5/4) < Real.log 4 := by
  have p := Real.log_lt_log (by positivity : 0 < ((5:ℝ)/4)^4)
    (by norm_num : ((5:ℝ)/4)^4 < 4)
  rw [Real.log_pow] at p
  norm_num at p
  exact p

theorem load_tie {u : ℝ} (hu : 0 < u) : load u u = Real.log 4 * u := by
  have a : Real.log (u+u) = Real.log 2 + Real.log u := by
    rw [← two_mul, Real.log_mul (by norm_num) hu.ne']
  have b : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [load,xlog,xlog,a,b]
  ring

theorem load_four_one {u : ℝ} (hu : 0 < u) :
    load (u*(4/5)) (u*(1/5)) = u * (Real.log (5/4) + Real.log 4 / 5) := by
  have m : u*(4/5) + u*(1/5) = u := by ring
  have l₁ : Real.log (4/5) = -Real.log (5/4) := by
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num)]
    ring
  have l₂ : Real.log (1/5) = -Real.log (5/4) - Real.log 4 := by
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  unfold load xlog
  rw [m,Real.log_mul hu.ne' (by norm_num),Real.log_mul hu.ne' (by norm_num),l₁,l₂]
  ring

theorem eq_entropy {A B : Table Bool}
    (hr : ∀ i, A i false + A i true = B i false + B i true)
    (h : load (A true false) (A true true) + load (A false false) (A false true) =
       load (B true false) (B true true) + load (B false false) (B false true)) :
    entropy A = entropy B := by
  have hm : total A = total B := Finset.sum_congr rfl (fun i _ => hr i)
  have hc : logLoad A = logLoad B := by
    simp only [load,hr] at h
    rw [logLoad,logLoad,Fintype.sum_bool,Fintype.sum_bool]
    linarith only [h]
  rw [entropy,entropy,hm,hc]

theorem row_witness : ∃ A B : Table Bool,
    (∀ i z, 0 ≤ A i z) ∧ (∀ i z, 0 ≤ B i z) ∧
    (∀ i, A i false + A i true = B i false + B i true) ∧
    0 < total A ∧ entropy A = entropy B ∧
    |hits A / total A - hits B / total B| = Real.log (5/4) / Real.log 4 := by
  let u := Real.log (5/4) + Real.log 4 / 5
  let w := Real.log 4 - 2*u
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hu : 0 < u := by unfold u; linarith only [log_cap_pos,hl]
  have hw : 0 < w := by unfold w u; linarith only [cap_strict,hl]
  let A : Table Bool := fun i z => if i then u else (if z then 0 else w)
  let B : Table Bool := fun i z => (if i then 2*u else w) * (if z then 1/5 else 4/5)
  have hr (i : Bool) : A i false + A i true = B i false + B i true := by
    cases i <;> simp [A,B] <;> ring
  have hm : total A = Real.log 4 := by
    simp [total,A,w]
    ring
  have hmb : total B = Real.log 4 := by
    rw [← hm]
    exact (Finset.sum_congr rfl (fun i _ => hr i)).symm
  refine ⟨A,B,?_,?_,hr,hm.symm ▸ hl,eq_entropy hr ?_,?_⟩
  · intro i z
    cases i <;> cases z <;> simp [A,hu.le,hw.le]
  · intro i z
    cases i <;> cases z <;> simp [B] <;> positivity
  · change load u u + load w 0 = load (2*u*(4/5)) (2*u*(1/5)) + load (w*(4/5)) (w*(1/5))
    have zero : load w 0 = 0 := by simp [load,xlog]
    rw [load_tie hu, zero, load_four_one (by positivity), load_four_one hw]
    change Real.log 4*u + 0 = 2*u*u + w*u
    unfold w
    ring
  · have hA : hits A = u + w := by
      simp [hits,A,max_eq_left hw.le]
    have hB : hits B = 2*u*(4/5) + w*(4/5) := by
      simp only [hits,Fintype.sum_bool,B,Bool.false_eq_true,ite_false,ite_true]
      rw [max_eq_left (by linarith : 2*u*(1/5) ≤ 2*u*(4/5)),
        max_eq_left (by linarith : w*(1/5) ≤ w*(4/5))]
    have he : hits A - hits B = -Real.log (5/4) := by
      rw [hA,hB]
      unfold w u
      ring
    rw [hm,hmb,← sub_div,he,abs_div,abs_neg,abs_of_pos log_cap_pos,abs_of_pos hl]

theorem row_extremum : IsGreatest {r : ℝ | ∃ A B : Table Bool,
    (∀ i z, 0 ≤ A i z) ∧ (∀ i z, 0 ≤ B i z) ∧
    (∀ i, A i false + A i true = B i false + B i true) ∧
    0 < total A ∧ entropy A = entropy B ∧
    |hits A / total A - hits B / total B| = r} (Real.log (5/4) / Real.log 4) := by
  refine ⟨row_witness,?_⟩
  rintro r ⟨A,B,ha,hb,hr,hm,hc,he⟩
  rw [← he]
  exact entropy_bound ha hb hr hm hc

end EntropyGap
