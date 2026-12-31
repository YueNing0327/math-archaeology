/-
SPDX-License-Identifier: Apache-2.0
Every positive rational order is exceptional for unrestricted count multisets.
-/
import Generic
namespace MomentBridge
noncomputable section

def X (a b : ℕ) : Multiset ℕ :=
  Multiset.replicate (a*b) 1 + {a^2}

def Y (a b : ℕ) : Multiset ℕ :=
  Multiset.replicate (a+b) a + Multiset.replicate ((a-1)*(b-1)) 0

theorem equal_length {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    (X a b).card = (Y a b).card := by
  simp only [X,Y,Multiset.card_add,Multiset.card_singleton,Multiset.card_replicate]
  have h : (a-1+1)*(b-1+1) = a*b := by
    rw [Nat.sub_add_cancel ha.le,Nat.sub_add_cancel hb.le]
  rw [add_mul, mul_add, mul_one,one_mul] at h
  omega

theorem equal_total (a b : ℕ) : (X a b).sum = (Y a b).sum := by
  simp only [X,Y,Multiset.sum_add,Multiset.sum_singleton,Multiset.sum_replicate,
    smul_eq_mul, mul_one,mul_zero,add_zero]
  ring

theorem unequal {a b : ℕ} (ha : 1 < a) (hb : 1 < b) : X a b ≠ Y a b := by
  have hx : (1:ℕ) ∈ X a b := by
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_replicate.mpr
      ⟨Nat.mul_ne_zero (by omega) (by omega), rfl⟩))
  have hy : (1:ℕ) ∉ Y a b := by simp [Y,Multiset.mem_replicate,ha.ne]
  exact fun e => hy (e ▸ hx)

/-- This construction works more generally whenever a^t is an integer b>1. -/
theorem equal_power {a b : ℕ} {t : ℝ} (ht : 0 < t) (ab : (a:ℝ)^t = b) :
    power ((X a b).map natural) t = power ((Y a b).map natural) t := by
  have hsq : ((a:ℝ)^2)^t = (b:ℝ)^2 := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), mul_comm,Real.rpow_mul_natCast
      (Nat.cast_nonneg _),ab]
  simp only [X,Y,power,natural,Multiset.map_add,Multiset.map_replicate,
    Multiset.map_singleton,Multiset.sum_add,Multiset.sum_replicate,
    Multiset.sum_singleton, nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_zero,Nat.cast_pow,Real.zero_rpow ht.ne',Real.one_rpow,hsq,ab]
  ring

theorem rational_witness (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    let a := 2^q
    let b := 2^p
    (X a b).card = (Y a b).card ∧ (X a b).sum = (Y a b).sum ∧
    X a b ≠ Y a b ∧ power ((X a b).map natural) ((p:ℝ)/q) =
                       power ((Y a b).map natural) ((p:ℝ)/q) := by
  intro a b
  have ha : 1 < a := Nat.one_lt_two_pow hq.ne'
  have hb : 1 < b := Nat.one_lt_two_pow hp.ne'
  refine ⟨equal_length ha hb,equal_total _ _,unequal ha hb,equal_power (by positivity) ?_⟩
  have hn : (q:ℝ) ≠ 0 := by positivity
  dsimp [a,b]
  rw [Nat.cast_pow,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      mul_div_cancel₀ _ hn, Real.rpow_natCast]

theorem rational_bad (q : ℚ) (hq : 0 < q) : (q : ℝ) ∈ bad natural := by
  have pos := Rat.num_pos.mpr hq
  have den := q.den_pos
  have he : (q:ℝ) = (q.num.toNat:ℝ) / q.den := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg pos.le).symm
  by_contra h
  obtain ⟨len,_,ne,eq⟩ := rational_witness q.num.toNat q.den (by omega) den
  exact ne (single_integer_order (by exact_mod_cast hq : 0 < (q:ℝ)) h len (by rw [he];exact eq))

theorem inside {l r : ℝ} (hl : 0 ≤ l) (hlt : l < r) :
    ∃ t : ℝ, t ∈ Set.Ioo l r ∧ t ∈ bad natural := by
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn hlt
  exact ⟨q,⟨lo,hi⟩,rational_bad q (by exact_mod_cast (hl.trans_lt lo))⟩

end
end MomentBridge
