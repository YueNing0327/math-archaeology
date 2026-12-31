/-
SPDX-License-Identifier: Apache-2.0
Two-step compression defects certify the off-diagonal norms.
-/
import Stability

namespace DeskStability
noncomputable section

variable {A : Type*} [NormedRing A] {P : A}

theorem two_step (hp : P*P=P) (x y : A) :
    err P [x,y] = P*x*(1-P)*y*P := by
  simp only [err,early,late,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  rw [mul_assoc (P*x*P) (P*y*P),mul_assoc (P*y) P P,hp]
  calc
    _ = P*x*y*P - P*x*P*y*P := by
      simp only [mul_assoc]
      rw [← mul_assoc P P, hp]
    _ = _ := by rw [mul_sub,mul_one,sub_mul,sub_mul]

variable [StarRing A] [CStarRing A]

theorem contractive (hp : P*P=P) (hs : star P=P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [hs,hp] at h
  nlinarith

theorem leak_sq (hp : P*P=P) (hs : star P=P) (x : A) :
    ‖err P [x,star x]‖ = ‖P*x*(1-P)‖ ^ 2 := by
  have hq : (1-P)*(1-P) = 1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  rw [two_step hp, sq, ← CStarRing.norm_self_mul_star]
  congr 1
  simp only [star_mul,star_sub,star_one,hs]
  rw [← mul_assoc (P*x*(1-P)), mul_assoc (P*x) (1-P) (1-P), hq]
  simp only [mul_assoc]

theorem leak_sq_rev (hp : P*P=P) (hs : star P=P) (x : A) :
    ‖err P [star x,x]‖ = ‖(1-P)*x*P‖ ^ 2 := by
  have h := leak_sq hp hs (star x)
  rw [star_star] at h
  rw [h, ← norm_star ((1-P)*x*P)]
  simp only [star_mul,star_sub,star_one,hs,mul_assoc]

/-- Uniform control by the two adjoint-pair defects. -/
theorem adjoint (hp : P*P=P) (hs : star P=P)
    {ρ ε : ℝ} (hr : 0 ≤ ρ) (he : 0 ≤ ε) (w : List A)
    (h : ∀ x ∈ w, ‖x‖ ≤ ρ ∧ ‖err P [x,star x]‖ ≤ ε ∧ ‖err P [star x,x]‖ ≤ ε) :
    ‖late P w - early P w‖ ≤ (w.length.choose 2 : ℝ) * ρ^(w.length-2) * ε := by
  have hq : (1-P)*(1-P) = 1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  have hqs : star (1-P) = 1-P := by rw [star_sub,star_one,hs]
  have htest (x : A) (mem : x ∈ w) :
      ‖x‖ ≤ ρ ∧ ‖P*x*(1-P)‖ ≤ Real.sqrt ε ∧ ‖(1-P)*x*P‖ ≤ Real.sqrt ε := by
    obtain ⟨hx,h1,h2⟩ := h x mem
    rw [leak_sq hp hs] at h1
    rw [leak_sq_rev hp hs] at h2
    exact ⟨hx, (Real.le_sqrt (norm_nonneg _) he).mpr h1, (Real.le_sqrt (norm_nonneg _) he).mpr h2⟩
  have hbound := equal_leaks hp (contractive hp hs) (contractive hq hqs) hr
    (Real.sqrt_nonneg ε) w htest
  rw [Real.sq_sqrt he] at hbound
  exact hbound

theorem symmetric (hp : P*P=P) (hs : star P=P)
    {ρ ε : ℝ} (hr : 0 ≤ ρ) (he : 0 ≤ ε) (w : List A)
    (h : ∀ x ∈ w, ‖x‖ ≤ ρ ∧ star x=x ∧ ‖err P [x,x]‖ ≤ ε) :
    ‖late P w - early P w‖ ≤ (w.length.choose 2 : ℝ) * ρ^(w.length-2) * ε := by
  apply adjoint hp hs hr he
  intro x mem
  obtain ⟨hx,s,hx2⟩ := h x mem
  rw [s]
  exact ⟨hx,hx2,hx2⟩

end
end DeskStability
