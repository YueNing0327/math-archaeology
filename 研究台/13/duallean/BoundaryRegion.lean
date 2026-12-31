/-
SPDX-License-Identifier: Apache-2.0
A convex region of finite score certificates. A harmless translation in the
probability coordinates gives it genuine interior at each positive marginal.
-/
import Support

open MeasureTheory Filter Finset RankRead RankRead.Law
open scoped Topology
noncomputable section
namespace DualClock
variable {C D : Type} [Fintype C] [Fintype D] {n : ℕ}

theorem test_zero (w : Law C) : Test w (0 : Scores C n) := by
  apply (test_iff _ _).mpr
  intro f
  simp only [Pi.zero_apply,E_const]
  exact (w.push f).H_nonneg

def joinLaw (w : Law C) (v : Law D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b = 1) : Law (C ⊕ D) where
  mass := Sum.elim (fun c => a*w.mass c) (fun d => b*v.mass d)
  nonneg x := by
    cases x with
    | inl c => exact mul_nonneg ha (w.nonneg c)
    | inr d => exact mul_nonneg hb (v.nonneg d)
  total := by
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,← mul_sum,total,mul_one,hs]

theorem join_mean (w : Law C) (v : Law D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b = 1) (f : C ⊕ D → ℝ) :
    (joinLaw w v ha hb hs).E f = a * w.E (fun c => f (.inl c)) +
      b * v.E (fun d => f (.inr d)) := by
  simp only [E,joinLaw,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,mul_sum]

abbrev Coordinates (n : ℕ) := (Fin n → ℝ) × ℝ × ℝ

def region (n : ℕ) : Set (Coordinates n) :=
  {x | ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (m : Model C n)
      (Y : Scores C n) (t : ℝ),
    Test m.w Y ∧ (∀ i, x.1 i = m.marginal.mass i + t) ∧
    x.2.1 ≤ m.noise ∧ x.2.2 ≤ m.earned Y}

theorem region_convex (n : ℕ) : Convex ℝ (region n) := by
  rintro x ⟨A,hA,dA,m,Y,t,hY,hp,hd,hy⟩ y ⟨B,hB,dB,k,Z,u,hZ,hq,he,hz⟩ a b ha hb hs
  let w := joinLaw m.w k.w ha hb hs
  let r := Sum.elim m.row k.row
  let V := Sum.elim Y Z
  let M := channel w r
  refine ⟨A ⊕ B,inferInstance,inferInstance,M,V,a*t+b*u,?_,?_,?_,?_⟩
  · intro q
    change w.E (fun c => best q (V c)) ≤ 0
    unfold w
    rw [join_mean]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hY q))
      (mul_nonpos_of_nonneg_of_nonpos hb (hZ q))
  · intro i
    change a*x.1 i+b*y.1 i = w.E (fun c => (r c).mass i) + _
    unfold w
    rw [join_mean,hp,hq]
    change a*(m.marginal.mass i+t)+b*(k.marginal.mass i+u) =
      (a*m.marginal.mass i + b*k.marginal.mass i) + _
    ring
  · change a*x.2.1 + b*y.2.1 ≤ w.E (fun c => (r c).H)
    unfold w
    rw [join_mean]
    exact add_le_add (mul_le_mul_of_nonneg_left hd ha) (mul_le_mul_of_nonneg_left he hb)
  · change a*x.2.2 + b*y.2.2 ≤ w.E (fun c => (r c).E (V c))
    unfold w
    rw [join_mean]
    exact add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)

def constant (p : Law (Fin n)) := channel (flat Unit) (fun _ => p)

theorem constant_marginal (p : Law (Fin n)) : (constant p).marginal = p := by
  ext i
  exact E_const (flat Unit) _

theorem constant_noise (p : Law (Fin n)) : (constant p).noise = p.H :=
  E_const (flat Unit) _

theorem constant_zero (p : Law (Fin n)) : (constant p).earned 0 = 0 := by
  simp [Model.earned,E]

theorem region_basic (p : Law (Fin n)) (t : ℝ) {d b : ℝ} (hd : d ≤ p.H) (hb : b ≤ 0) :
    ((fun i => p.mass i+t),d,b) ∈ region n := by
  refine ⟨Unit,inferInstance,inferInstance,constant p,0,t,test_zero _,?_,?_,?_⟩
  · simp only [constant_marginal,implies_true]
  · exact hd.trans (constant_noise p).ge
  · exact hb.trans (constant_zero p).ge

variable [NeZero n]

def offset (v : Fin n → ℝ) := (∑ i, v i - 1) / n

def normed (v : Fin n → ℝ) (i : Fin n) := v i - offset v

def rawH (v : Fin n → ℝ) := -(∑ i, normed v i * Real.log (normed v i))

theorem normed_sum (v : Fin n → ℝ) : ∑ i, normed v i = 1 := by
  simp only [normed,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,offset]
  rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
  ring

omit [NeZero n] in
theorem offset_zero (p : Law (Fin n)) : offset p.mass = 0 := by rw [offset,total,sub_self,zero_div]

omit [NeZero n] in
theorem normed_mass (p : Law (Fin n)) (i : Fin n) : normed p.mass i = p.mass i := by
  rw [normed,offset_zero,sub_zero]

omit [NeZero n] in
theorem normed_continuous (i : Fin n) : Continuous (fun x : Coordinates n => normed x.1 i) := by
  have hu : Continuous (fun x : Coordinates n => ∑ j, x.1 j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_fst
  exact ((continuous_apply i).comp continuous_fst).sub ((hu.sub continuous_const).div_const _)

omit [NeZero n] in
theorem rawH_continuous (n : ℕ) : Continuous (fun x : Coordinates n => rawH x.1) :=
  (continuous_finsetSum _ fun i _ => Real.continuous_mul_log.comp (normed_continuous i)).neg

theorem region_interior (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i) {d : ℝ} (hd : d < p.H) :
    (p.mass,d,-1) ∈ interior (region n) := by
  rw [mem_interior_iff_mem_nhds]
  let x : Coordinates n := (p.mass,d,-1)
  have hl : ∀ᶠ y in 𝓝 x, ∀ i, 0 < normed y.1 i := by
    refine eventually_all.mpr fun i => (normed_continuous i).continuousAt.eventually (lt_mem_nhds ?_)
    exact (hp i).trans_eq (normed_mass p i).symm
  have he : rawH p.mass = p.H := by simp only [rawH,normed_mass,H,E]
  have hd' : ∀ᶠ y in 𝓝 x, y.2.1 < rawH y.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_lt
      (rawH_continuous n).continuousAt (hd.trans_eq he.symm)
  have hb : ∀ᶠ y in 𝓝 x, y.2.2 < 0 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually (gt_mem_nhds (by
      change (-1:ℝ) < 0
      norm_num))
  filter_upwards [hl,hd',hb] with y hy h₁ h₂
  let q : Law (Fin n) := ⟨normed y.1,fun i => (hy i).le,normed_sum _⟩
  have heq : (fun i => q.mass i + offset y.1) = y.1 := by
    funext i
    exact sub_add_cancel _ _
  have hz := region_basic q (offset y.1) (d := y.2.1) (b := y.2.2) h₁.le h₂.le
  rw [heq] at hz
  exact hz

theorem region_realize (p : Law (Fin n)) {d b : ℝ} (hd : 0 ≤ d)
    (h : (p.mass,d,b) ∈ region n) : Achieves p d b := by
  obtain ⟨A,hA,dA,m,Y,t,hY,hp,hd',hb⟩ := h
  have hp' : ∀ i, p.mass i = m.marginal.mass i + t := hp
  have he : ∑ i, p.mass i = ∑ i, (m.marginal.mass i + t) :=
    sum_congr rfl fun i _ => hp' i
  rw [sum_add_distrib,total,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  have ht : t = 0 := (mul_eq_zero.mp (left_eq_add.mp he)).resolve_left
    (by exact_mod_cast NeZero.ne n)
  have hp'' : p = m.marginal := by
    ext i
    rw [hp',ht,add_zero]
  obtain ⟨D,hD,dD,q,hq,hm,he',hs⟩ := m.refine_certificate hd hd' hY
  exact ⟨D,hD,dD,q,hq,hm.trans hp''.symm,he',hb.trans hs⟩

end DualClock
