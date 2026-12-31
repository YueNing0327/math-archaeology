/-
SPDX-License-Identifier: Apache-2.0
Detect zero correction, zero spread, and zero collision loss in the original table.
-/
import PairLedger

noncomputable section
namespace PairDefect
open Finset
open scoped Classical

variable {U A I : Type*} [Fintype U] [Fintype I]

lemma vanish {f : U → ℝ} (nonneg : ∀ u, 0 ≤ f u) (zero : ∑ u, f u = 0) (u : U) :
    f u = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp zero u (mem_univ _)

lemma root_gap {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (e : gap x c = 0) : x = c := by
  have d : 0 < 2*c*x^2 := by positivity
  have n : 0 < 2*c*x+c^2+1 := by positivity
  unfold gap at e
  rw [div_eq_zero_iff,mul_eq_zero] at e
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((e.resolve_right d.ne').resolve_right n.ne'))

variable (T : I → U → A)

/-- Every row's block in every column has the reference size m/r. -/
def Uniform (r : ℝ) : Prop := ∀ i u, mass (T i) u = count U / r

/-- Number of columns that cannot distinguish rows u and v. -/
def agreements (u v : U) : ℝ := #(univ.filter (fun i => T i v = T i u))

/-- A constant number of agreements on each pair of distinct rows. -/
def Regular (r : ℝ) : Prop := ∀ u v, u ≠ v →
  agreements T u v = count I * (count U / r - 1) / (count U - 1)

/-- A nonsingleton intersection of two blocks is as large as a whole block. -/
def Unsplittable (r : ℝ) : Prop := ∀ i j u v, u ≠ v →
  joint (T i) (T j) v = joint (T i) (T j) u → mass (joint (T i) (T j)) u = count U / r

theorem uniform_of_correction {r : ℝ} (hr : 0 < r) (small : r ≤ count U)
    (budget : Budget T r) (e : correction T r = 0) : Uniform T r := by
  have p := div_pos (hr.trans_le small) hr
  let c := √(count U/r)
  have pos : 0 < c := Real.sqrt_pos.mpr p
  have h : 1 ≤ c^2 := by
    unfold c
    rw [Real.sq_sqrt p.le]
    exact (one_le_div hr).mpr small
  have sl : 0 ≤ slope c :=
    div_nonneg (mul_nonneg pos.le (sub_nonneg.mpr h)) (by norm_num)
  have z : remainder T c = 0 := by
    unfold correction at e
    change slope c * (count I*r - supportTotal T) + remainder T c = 0 at e
    linarith only [e,mul_nonneg sl (sub_nonneg.mpr (show supportTotal T ≤ count I*r from budget)),
      remainder_nonneg T pos.le]
  intro i u
  have zi := vanish (f:=fun j => dispersion (T j) c)
    (fun j => dispersion_nonneg (T j) pos.le) z i
  have zu := vanish (f:=fun v => gap (√(mass (T i) v)) c)
    (fun v => gap_nonneg (Real.sqrt_nonneg _) pos.le) zi u
  have rtu := root_gap (Real.sqrt_pos.mpr (mass_pos _ _)) pos zu
  have eq := congrArg (fun x : ℝ => x^2) rtu
  simpa only [c,Real.sq_sqrt (mass_pos _ _).le,Real.sq_sqrt p.le] using eq

theorem uniform_totals {r : ℝ} (hr : 0 < r) (hm : 0 < count U)
    (bal : Uniform T r) :
    diagonal T = count I * (count U - r) ∧ correction T r = 0 := by
  have e : count U * (count U/r)⁻¹ = r := by field_simp
  have occ (i) : occupied (T i) = r := by
    rw [← reciprocal_sum]
    simp only [bal i,sum_const,card_univ,nsmul_eq_mul]
    exact e
  have total : supportTotal T = count I * r := by simp [supportTotal,occ,count]
  have rem : remainder T (√(count U/r)) = 0 := by
    unfold remainder dispersion
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro u _
    rw [bal i u]
    simp [gap]
  constructor
  · rw [diagonal_eq,total,mul_sub]
  · simp [correction,total,rem]

theorem uniform_load {r : ℝ} (bal : Uniform T r) {u v : U} (ne : u ≠ v) :
    features T u v = agreements T u v / √(count U/r) := by
  unfold features agreements
  unfold Uniform at bal
  simp [weight,bal,ne]
  rw [← sum_filter,sum_const,nsmul_eq_mul,← div_eq_mul_inv]

theorem uniform_mean {r : ℝ} (hr : 0 < r) (hm : 1 < count U) (bal : Uniform T r) :
    loadMean (features T) * √(count U/r) = count I * (count U / r - 1) / (count U - 1) := by
  have p := zero_lt_one.trans hm
  have d := sub_pos.mpr hm
  obtain ⟨di,co⟩ := uniform_totals T hr p bal
  unfold loadMean
  rw [adjusted_sum T hr p,di,co,add_zero,div_mul_eq_mul_div,mul_comm _ (√(count U/r)),
    ← mul_assoc,Real.mul_self_sqrt (div_pos p hr).le]
  field_simp

theorem spread_zero_iff {r : ℝ} (hr : 0 < r) (hm : 1 < count U) (bal : Uniform T r) :
    spread (features T) = 0 ↔ Regular T r := by
  have p := Real.sqrt_pos.mpr (div_pos (zero_lt_one.trans hm) hr)
  have point (u v : U) (e : u ≠ v) :
      (features T u v - loadMean (features T))^2 = 0 ↔
        agreements T u v = count I * (count U / r - 1) / (count U - 1) := by
    rw [sq_eq_zero_iff,sub_eq_zero,uniform_load T bal e,div_eq_iff p.ne',
      uniform_mean T hr hm bal]
  let f := fun u v => if u = v then (0:ℝ) else (features T u v - loadMean (features T))^2
  have nn (u v : U) : 0 ≤ f u v := by unfold f; split <;> positivity
  constructor
  · intro e u v ne
    have eu := vanish (f:=fun i => ∑ j, f i j) (fun i => sum_nonneg fun j _ => nn i j) e u
    have ev := vanish (nn u) eu v
    apply (point u v ne).mp
    simpa only [f,ne,ite_false] using ev
  · intro reg
    apply sum_eq_zero
    intro u _
    apply sum_eq_zero
    intro v _
    split
    · rfl
    next ne => exact (point u v ne).mpr (reg u v ne)

omit [Fintype I] in
lemma product_exact {r : ℝ} (bal : Uniform T r) (i j : I) (u v : U) :
    share (joint (T i) (T j)) u v - weight (T i) u v * weight (T j) u v = 0 ↔
    (u ≠ v → joint (T i) (T j) v = joint (T i) (T j) u →
      mass (joint (T i) (T j)) u = count U/r) := by
  have pos : 0 < count U/r := (bal i u) ▸ mass_pos (T i) u
  by_cases ne : u = v
  · subst v
    simp [share,weight_diag]
  by_cases a : T i v = T i u
  · by_cases b : T j v = T j u
    · rw [sub_eq_zero]
      simp [share,weight,bal i u,bal j u,ne,a,b,joint,← sq,inv_pow,Real.sq_sqrt pos.le]
      rw [← inv_div,inv_inj]
    · simp [share,weight,joint,b]
  · simp [share,weight,joint,a]

theorem collision_zero_iff {r : ℝ} (bal : Uniform T r) :
    collisionLoss T = 0 ↔ Unsplittable T r := by
  let f := fun i j u v => share (joint (T i) (T j)) u v - weight (T i) u v * weight (T j) u v
  have nn (i j u v) : 0 ≤ f i j u v := sub_nonneg.mpr (product_share _ _ _ _)
  constructor
  · intro e i j u v
    have nv (a b x) : 0 ≤ ∑ y, f a b x y := sum_nonneg fun y _ => nn a b x y
    have nu (a b) : 0 ≤ ∑ x, ∑ y, f a b x y := sum_nonneg fun x _ => nv a b x
    have ni (a) : 0 ≤ ∑ b, ∑ x, ∑ y, f a b x y := sum_nonneg fun b _ => nu a b
    exact (product_exact T bal i j u v).mp
      (vanish (nn i j u) (vanish (nv i j) (vanish (nu i) (vanish ni e i) j) u) v)
  · intro e
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => sum_eq_zero fun u _ =>
      sum_eq_zero fun v _ => (product_exact T bal i j u v).mpr (e i j u v)

end PairDefect
