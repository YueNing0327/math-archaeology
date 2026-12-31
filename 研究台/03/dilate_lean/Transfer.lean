/-
SPDX-License-Identifier: Apache-2.0
A finite list of extra powers of order at least three can be imposed
with arbitrarily small change in the signed difference of hit rates.
-/
import Dilate

noncomputable section
namespace MomentLift

def gain (t : ℝ) (p : Row) : ℝ := max (p.1+t) p.2 - max p.1 (p.2+t)
def rate (t : ℝ) (R : Rows) := value (gain t) R / value (mass t) R

theorem row_control {t : ℝ} (ht : 0 ≤ t) {p : Row} (h : 0 ≤ p.1 ∧ 0 ≤ p.2) :
    |gain t p| ≤ mass t p := by
  obtain ⟨u,v⟩ := h
  have p₁ := le_max_left (p.1+t) p.2
  have p₂ := le_max_right (p.1+t) p.2
  have q₁ := le_max_left p.1 (p.2+t)
  have q₂ := le_max_right p.1 (p.2+t)
  unfold gain mass
  rw [abs_le]
  constructor
  · rcases max_choice p.1 (p.2+t) with r|r <;> linarith
  · rcases max_choice (p.1+t) p.2 with r|r <;> linarith

theorem control {t : ℝ} (ht : 0 ≤ t) {R : Rows} (h : Valid R) :
    |value (gain t) R| ≤ value (mass t) R := by
  induction R with
  | nil => simp
  | cons p R ih =>
    have u := row_control ht (h p List.mem_cons_self)
    have v := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [value_cons,value_cons]
    exact (abs_add_le _ _).trans (add_le_add u v)

/-- The reversed part has at most a² times the original mass. -/
theorem transform_error (a k : ℕ) {t : ℝ} (ht : 0 ≤ t) {R : Rows} (h : Valid R) :
    |value (gain t) (transform a k t R) - (a:ℝ)^k * value (gain t) R| ≤
      (a:ℝ)^2 * value (mass t) R := by
  induction R with
  | nil => simp [transform]
  | cons p R ih =>
    have valid : Valid (spread a t p.swap) := by
      intro q hq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      obtain ⟨u,v⟩ := h p List.mem_cons_self
      simp only [piece,Prod.fst_swap,Prod.snd_swap]
      constructor <;> positivity
    have step := control ht valid
    have m : mass t p.swap = mass t p := by simp [mass,add_comm]
    rw [spread_mass,m] at step
    have rest := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    have eq : transform a k t (p::R) =
        (List.replicate (a^k) p ++ spread a t p.swap) ++ transform a k t R := rfl
    rw [eq, value_append, value_append, value_replicate, Nat.cast_pow, value_cons,
        value_cons, mul_add, mul_add]
    rw [show (a:ℝ)^k * gain t p + value (gain t) (spread a t p.swap) +
        value (gain t) (transform a k t R) - ((a:ℝ)^k * gain t p + (a:ℝ)^k * value (gain t) R) =
        value (gain t) (spread a t p.swap) +
          (value (gain t) (transform a k t R) - (a:ℝ)^k * value (gain t) R) by ring]
    exact (abs_add_le _ _).trans (add_le_add step rest)

theorem transform_pos {a : ℕ} (k : ℕ) (ha : 0 < a) {t : ℝ} {R : Rows}
    (h : 0 < value (mass t) R) : 0 < value (mass t) (transform a k t R) := by
  rw [transform_mass]
  positivity

theorem rate_step {a k : ℕ} (ha : 0 < a) (hk : 3 ≤ k) {t : ℝ} (ht : 0 ≤ t)
    {R : Rows} (h : Valid R) (hm : 0 < value (mass t) R) :
    |rate t (transform a k t R) - rate t R| ≤ 2 / (a:ℝ) := by
  have hp : (0:ℝ) < a := by exact_mod_cast ha
  have hg := control ht h
  have he := transform_error a k ht h
  have up : (a:ℝ)^3 ≤ (a:ℝ)^k :=
    pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ a from ha)) hk
  have newmass := transform_pos k ha hm
  have eq : (value (gain t) R / value (mass t) R) *
      value (mass t) (transform a k t R) =
      (a:ℝ)^k * value (gain t) R + (a:ℝ)^2 * value (gain t) R := by
    rw [transform_mass]
    field_simp
  have frac : rate t (transform a k t R) - rate t R =
      ((value (gain t) (transform a k t R) - (a:ℝ)^k * value (gain t) R) -
      (a:ℝ)^2 * value (gain t) R) / value (mass t) (transform a k t R) := by
    rw [rate,rate,eq_div_iff newmass.ne',sub_mul,div_mul_cancel₀ _ newmass.ne',eq]
    ring
  rw [frac,abs_div,abs_of_pos newmass,div_le_div_iff₀ newmass hp]
  have cap : |(a:ℝ)^2 * value (gain t) R| ≤ (a:ℝ)^2 * value (mass t) R := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hg (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add he cap)) hp.le).trans ?_
  rw [transform_mass]
  linarith only [mul_le_mul_of_nonneg_right up hm.le,
    mul_nonneg (sq_nonneg (a:ℝ)) hm.le]

theorem enforce_pos {a : ℕ} (ha : 0 < a) (K : List ℕ)
    {t : ℝ} {R : Rows} (h : 0 < value (mass t) R) :
    0 < value (mass t) (enforce a t K R) := by
  induction K with
  | nil => exact h
  | cons k K ih => exact transform_pos _ ha ih

theorem rate_error {a : ℕ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t)
    {R : Rows} (h : Valid R) (hm : 0 < value (mass t) R)
    (K : List ℕ) (hk : ∀ k ∈ K, 3 ≤ k) :
    |rate t (enforce a t K R) - rate t R| ≤ (K.length:ℝ) * (2 / (a:ℝ)) := by
  induction K with
  | nil => simp [enforce]
  | cons k K ih =>
    have u := rate_step ha (hk k List.mem_cons_self) ht (enforce_valid a ht K h)
      (enforce_pos ha K hm)
    have v := ih (fun j hj => hk j (List.mem_cons_of_mem k hj))
    rw [enforce,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ (rate t (enforce a t K R)) _).trans (add_le_add u v)

/-- Keep entropy and every previous zero power difference. Impose any
finite list (even with repeated orders) above the quadratic threshold. -/
theorem transfer {t : ℝ} (ht : 0 ≤ t) {R : Rows} (h : Valid R) (hm : 0 < value (mass t) R)
    (hx : value (gap xlog t) R = 0) (K : List ℕ) (hk : ∀ k ∈ K, 3 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℕ, 0 < a ∧
      Valid (enforce a t K R) ∧ 0 < value (mass t) (enforce a t K R) ∧
      value (gap xlog t) (enforce a t K R) = 0 ∧
      (∀ j, j ∈ K ∨ value (gap (power j) t) R = 0 →
        value (gap (power j) t) (enforce a t K R) = 0) ∧
      |rate t (enforce a t K R) - rate t R| < ε := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((K.length:ℝ)*2/ε)
  have hap : 0 < (a:ℝ) := lt_of_le_of_lt (by positivity) ha
  have hapos : 0 < a := by exact_mod_cast hap
  refine ⟨a,hapos,enforce_valid a ht K h,enforce_pos hapos K hm,enforce_xlog a t K hx,
    fun j => enforce_power a j t K R, (rate_error hapos ht h hm K hk).trans_lt ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ hap,mul_comm ε]
  exact (div_lt_iff₀ hε).mp ha

/-- Integrality is preserved: the shift is unchanged. -/
def Integral (R : Rows) : Prop := ∀ p ∈ R, ∃ x y : ℕ, p = ((x:ℝ),(y:ℝ))

theorem transform_integral (a k t : ℕ) {R : Rows} (h : Integral R) :
    Integral (transform a k t R) := by
  intro q hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (List.mem_replicate.mp hq).2.symm ▸ h p hp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨x,y,rfl⟩ := h p hp
    exact ⟨a*y+i*t,a*x+i*t,by simp [piece]⟩

theorem enforce_integral (a t : ℕ) (K : List ℕ) {R : Rows} (h : Integral R) :
    Integral (enforce a t K R) := by
  induction K with
  | nil => exact h
  | cons k K ih => exact transform_integral _ _ _ ih

theorem transform_length (a k : ℕ) (t : ℝ) (R : Rows) :
    (transform a k t R).length = (a^k + a) * R.length := by
  induction R with
  | nil => simp [transform]
  | cons p R ih =>
    change ((List.replicate (a^k) p ++ spread a t p.swap) ++ transform a k t R).length = _
    simp only [List.length_append,List.length_replicate,spread,List.length_map,
      List.length_range,ih,List.length_cons]
    ring

end MomentLift
