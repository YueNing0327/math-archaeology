/-
SPDX-License-Identifier: Apache-2.0
Replicate and pad to a power of two rows without losing exact moment
or x log x equalities. A padding row (0,0) has mass t, not zero!
-/
import Transfer

noncomputable section
namespace MomentLift

def pad (c d : ℕ) (R : Rows) : Rows :=
  (List.replicate c R).flatten ++ List.replicate d (0,0)

theorem pad_value (c d : ℕ) (R : Rows) (f : Row → ℝ) :
    value f (pad c d R) = c * value f R + d * f (0,0) := by
  have copies : value f (List.replicate c R).flatten = c * value f R := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [List.replicate_succ,List.flatten_cons,value_append,ih,Nat.cast_add,Nat.cast_one]
      ring
  rw [pad,value_append,copies,value_replicate]

theorem pad_length (c d : ℕ) (R : Rows) : (pad c d R).length = c*R.length+d := by
  have copies : (List.replicate c R).flatten.length = c*R.length := by
    induction c with
    | zero => simp
    | succ c ih =>
      rw [List.replicate_succ,List.flatten_cons,List.length_append,ih]
      ring
  rw [pad,List.length_append,copies,List.length_replicate]

theorem pad_integral (c d : ℕ) {R : Rows} (h : Integral R) :
    Integral (pad c d R) := by
  intro q hq
  rcases List.mem_append.mp hq with u|u
  · obtain ⟨S,hS,hq⟩ := List.mem_flatten.mp u
    rw [(List.mem_replicate.mp hS).2] at hq
    exact h q hq
  · exact ⟨0,0,by simpa using (List.mem_replicate.mp u).2⟩

theorem integral_valid {R : Rows} (h : Integral R) : Valid R := by
  intro p hp
  obtain ⟨x,y,rfl⟩ := h p hp
  exact ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

theorem pad_gap (c d : ℕ) (t : ℝ) (R : Rows) (f : ℝ → ℝ) :
    value (gap f t) (pad c d R) = c * value (gap f t) R := by
  rw [pad_value]
  simp [gap,add_comm]

theorem pad_mass (c d : ℕ) (t : ℝ) (R : Rows) :
    value (mass t) (pad c d R) = c * value (mass t) R + d*t := by
  rw [pad_value]
  simp [mass]

theorem length_bound (t : ℝ) {R : Rows} (h : Valid R) :
    (R.length:ℝ)*t ≤ value (mass t) R := by
  induction R with
  | nil => simp
  | cons p R ih =>
    obtain ⟨u,v⟩ := h p List.mem_cons_self
    have w := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [value_cons,List.length_cons,Nat.cast_add,Nat.cast_one,mass]
    linarith only [u,v,w]

theorem pad_pos {c : ℕ} (hc : 0 < c) (d : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {R : Rows} (hm : 0 < value (mass t) R) :
    0 < value (mass t) (pad c d R) := by
  rw [pad_mass]
  positivity

theorem pad_error {c d : ℕ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) {R : Rows}
    (h : Valid R) (hm : 0 < value (mass t) R) (hd : d < R.length) :
    |rate t (pad c d R) - rate t R| ≤ 1/(c:ℝ) := by
  let M := value (mass t) R
  let D := value (gain t) R
  have mp : 0 < M := hm
  have cp : 0 < (c:ℝ) := by exact_mod_cast hc
  have dm : (d:ℝ)*t ≤ M :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hd.le) ht).trans (length_bound t h)
  have db : |D| ≤ M := control ht h
  have cm : 0 < (c:ℝ)*M + d*t := by positivity
  have diff : rate t (pad c d R) - rate t R =
      -(D*(d*t))/(((c:ℝ)*M + d*t)*M) := by
    rw [rate,rate,pad_mass,pad_value]
    have z : gain t (0,0) = 0 := by simp [gain,max_comm]
    rw [z,mul_zero,add_zero]
    change (c:ℝ)*D / (c*M + d*t) - D/M = _
    rw [div_sub_div _ _ cm.ne' mp.ne']
    congr 1
    ring
  rw [diff,abs_div,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)*t),
    abs_of_pos (mul_pos cm mp),div_le_div_iff₀ (mul_pos cm mp) cp]
  have b := mul_le_mul db dm (by positivity) mp.le
  linarith only [mul_le_mul_of_nonneg_right b cp.le,
    mul_nonneg (by positivity : (0:ℝ) ≤ d*t) mp.le]

theorem binary_padding {t : ℝ} (ht : 0 ≤ t) {R : Rows} (h : Integral R)
    (hm : 0 < value (mass t) R) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Rows) (n : ℕ), S.length = 2^n ∧ Integral S ∧ 0 < value (mass t) S ∧
      (∀ f, value (gap f t) R = 0 → value (gap f t) S = 0) ∧
      |rate t S - rate t R| < ε := by
  obtain ⟨b,hb⟩ := exists_nat_gt (1/ε)
  have hlen : 0 < R.length := by
    by_contra! z
    have emp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero z)
    simp [emp] at hm
  let n := b*R.length
  let c := 2^n / R.length
  let d := 2^n % R.length
  have large : b ≤ c := (Nat.le_div_iff_mul_le hlen).mpr (Nat.lt_two_pow_self (n := n)).le
  have hb' : 1/ε < (c:ℝ) := hb.trans_le (by exact_mod_cast large)
  have hc : 0 < (c:ℝ) := lt_trans (by positivity) hb'
  have hcp : 0 < c := by exact_mod_cast hc
  refine ⟨pad c d R,n,?_,pad_integral _ _ h,pad_pos hcp d ht hm,?_,?_⟩
  · rw [pad_length,mul_comm]
    exact Nat.div_add_mod _ _
  · intro f hf
    rw [pad_gap,hf,mul_zero]
  · refine (pad_error hcp ht (integral_valid h) hm (Nat.mod_lt _ hlen)).trans_lt ?_
    rw [div_lt_iff₀ hc,mul_comm]
    exact (div_lt_iff₀ he).mp hb'

/-- Strong form for integer inputs: power-of-two row count and arbitrarily small
error, preserving every earlier zero order and all new orders in K. -/
theorem binary_transfer (t : ℕ) {R : Rows} (h : Integral R)
    (hm : 0 < value (mass t) R) (hx : value (gap xlog t) R = 0)
    (K : List ℕ) (hk : ∀ k ∈ K, 3 ≤ k) {ε : ℝ} (he : 0 < ε) :
    ∃ (S : Rows) (n : ℕ), S.length = 2^n ∧ Integral S ∧ 0 < value (mass t) S ∧
      value (gap xlog t) S = 0 ∧
      (∀ j, j ∈ K ∨ value (gap (power j) t) R = 0 → value (gap (power j) t) S = 0) ∧
      |rate t S - rate t R| < ε := by
  obtain ⟨a,_,_,m,x,p,q⟩ := transfer (Nat.cast_nonneg t) (integral_valid h) hm hx K hk (half_pos he)
  obtain ⟨S,n,c,i,u,v,w⟩ := binary_padding (Nat.cast_nonneg t) (enforce_integral a t K h)
    m (half_pos he)
  exact ⟨S,n,c,i,u,v _ x,fun j hj => v _ (p j hj),
    (abs_sub_le _ (rate t (enforce a t K R)) _).trans_lt
      ((add_lt_add w q).trans_eq (add_halves ε))⟩

end MomentLift
