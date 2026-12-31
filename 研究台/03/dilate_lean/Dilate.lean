/-
SPDX-License-Identifier: Apache-2.0
A finite list of row types. Entries are repeated, not deduplicated.
A row (x,y) stands for A = (x,y+t), B = (x+t,y).
-/
import Conjectures.MolsTen.DeltaEncodingTelescopingIdentity

open Finset
noncomputable section
namespace MomentLift

abbrev Row := ℝ × ℝ
abbrev Rows := List Row

def value (f : Row → ℝ) (R : Rows) : ℝ := (R.map f).sum
def gap (f : ℝ → ℝ) (t : ℝ) (p : Row) : ℝ :=
  (f (p.1+t) + f p.2) - (f p.1 + f (p.2+t))
def mass (t : ℝ) (p : Row) : ℝ := p.1 + p.2 + t
def xlog (x : ℝ) : ℝ := x * Real.log x
def power (j : ℕ) (x : ℝ) : ℝ := x ^ j
def Valid (R : Rows) : Prop := ∀ p ∈ R, 0 ≤ p.1 ∧ 0 ≤ p.2

def piece (a : ℕ) (t : ℝ) (p : Row) (i : ℕ) : Row :=
  (a*p.1+i*t, a*p.2+i*t)
def spread (a : ℕ) (t : ℝ) (p : Row) : Rows :=
  (List.range a).map (piece a t p)

@[simp] theorem value_nil (f : Row → ℝ) : value f [] = 0 := rfl
@[simp] theorem value_cons (f : Row → ℝ) (p : Row) (R : Rows) :
    value f (p::R) = f p + value f R := by simp [value]
@[simp] theorem value_append (f : Row → ℝ) (R S : Rows) :
    value f (R ++ S) = value f R + value f S := by simp [value]
@[simp] theorem value_replicate (f : Row → ℝ) (n : ℕ) (p : Row) :
    value f (List.replicate n p) = n * f p := by
  simp [value, List.sum_replicate]

theorem value_range (a : ℕ) (g : ℕ → Row) (f : Row → ℝ) :
    value f ((List.range a).map g) = ∑ i ∈ range a, f (g i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ,List.map_append,value_append,ih,sum_range_succ]
    simp

theorem telescope (a : ℕ) (g : ℕ → Row) (f : Row → ℝ) (F : ℕ → ℝ)
    (h : ∀ i, f (g i) = F (i+1) - F i) :
    value f ((List.range a).map g) = F a - F 0 := by
  rw [value_range, ← (Conjectures.MolsTen.DeltaEncodingTelescopingIdentity a F).1]
  exact sum_congr rfl (fun i _ => h i)

/-- Adjacent grid endpoints cancel for *any* test function. -/
theorem spread_gap (a : ℕ) (t : ℝ) (p : Row) (f : ℝ → ℝ) :
    value (gap f t) (spread a t p) =
    (f (a*(p.1+t)) - f (a*p.1)) - (f (a*(p.2+t)) - f (a*p.2)) := by
  let F (i : ℕ) := f (a*p.1+i*t) - f (a*p.2+i*t)
  have u (i : ℕ) : gap f t (piece a t p i) = F (i+1) - F i := by
    simp only [gap,piece,F,Nat.cast_add,Nat.cast_one]
    rw [show a*p.1+(i+1:ℝ)*t = a*p.1+i*t+t by ring,
        show a*p.2+(i+1:ℝ)*t = a*p.2+i*t+t by ring]
    ring
  rw [spread,telescope a _ _ F u]
  simp only [F,Nat.cast_zero,zero_mul,add_zero,mul_add]
  ring

theorem spread_power (a j : ℕ) (t : ℝ) (p : Row) :
    value (gap (power j) t) (spread a t p) = (a:ℝ)^j * gap (power j) t p := by
  rw [spread_gap]
  simp only [gap,power,mul_pow]
  ring

theorem xlog_mul (x y : ℝ) :
    xlog (x*y) = x*xlog y + y*xlog x := by
  by_cases hx : x = 0
  · simp [hx,xlog]
  by_cases hy : y = 0
  · simp [hy,xlog]
  unfold xlog
  rw [Real.log_mul hx hy]
  ring

/-- Includes zero cells and even a zero dilation. -/
theorem spread_xlog (a : ℕ) (t : ℝ) (p : Row) :
    value (gap xlog t) (spread a t p) = a * gap xlog t p := by
  rw [spread_gap]
  simp only [gap,xlog_mul]
  ring

theorem spread_mass (a : ℕ) (t : ℝ) (p : Row) :
    value (mass t) (spread a t p) = (a:ℝ)^2 * mass t p := by
  let F (i : ℕ) := (i:ℝ)*a*(p.1+p.2)+(i:ℝ)^2*t
  have u (i : ℕ) : mass t (piece a t p i) = F (i+1) - F i := by
    simp only [mass,piece,F,Nat.cast_add,Nat.cast_one]
    ring
  rw [spread,telescope a _ _ F u]
  simp only [F,mass,Nat.cast_zero]
  ring

/-- Add one reversed dilation to a^k copies of each original row. -/
def transform (a k : ℕ) (t : ℝ) (R : Rows) : Rows :=
  R.flatMap (fun p => List.replicate (a^k) p ++ spread a t p.swap)

theorem preserve_valid (a k : ℕ) {t : ℝ} (ht : 0 ≤ t) {R : Rows} (h : Valid R) :
    Valid (transform a k t R) := by
  intro q hq
  obtain ⟨p,hp,hq⟩ := List.mem_flatMap.mp hq
  rcases List.mem_append.mp hq with hq|hq
  · exact (List.mem_replicate.mp hq).2.symm ▸ h p hp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    obtain ⟨hx,hy⟩ := h p hp
    simp only [piece,Prod.fst_swap,Prod.snd_swap]
    constructor <;> positivity

theorem scale (a k : ℕ) (t : ℝ) (R : Rows) (f : Row → ℝ) (c : ℝ)
    (h : ∀ p : Row, value f (spread a t p.swap) = c * f p) :
    value f (transform a k t R) = ((a:ℝ)^k + c) * value f R := by
  induction R with
  | nil => simp [transform]
  | cons p R ih =>
    change value f ((List.replicate (a^k) p ++ spread a t p.swap) ++ transform a k t R) = _
    rw [value_append,value_append,value_replicate,h,ih,value_cons,Nat.cast_pow]
    ring

theorem transform_power (a k j : ℕ) (t : ℝ) (R : Rows) :
    value (gap (power j) t) (transform a k t R) =
      ((a:ℝ)^k - (a:ℝ)^j) * value (gap (power j) t) R := by
  rw [sub_eq_add_neg]
  apply scale
  intro p
  rw [spread_power]
  simp only [gap,Prod.fst_swap,Prod.snd_swap]
  ring

theorem kill (a k : ℕ) (t : ℝ) (R : Rows) :
    value (gap (power k) t) (transform a k t R) = 0 := by
  rw [transform_power,sub_self,zero_mul]

theorem transform_xlog (a k : ℕ) (t : ℝ) (R : Rows) :
    value (gap xlog t) (transform a k t R) =
      ((a:ℝ)^k - a) * value (gap xlog t) R := by
  rw [sub_eq_add_neg]
  apply scale
  intro p
  rw [spread_xlog]
  simp only [gap,Prod.fst_swap,Prod.snd_swap]
  ring

theorem transform_mass (a k : ℕ) (t : ℝ) (R : Rows) :
    value (mass t) (transform a k t R) =
      ((a:ℝ)^k + (a:ℝ)^2) * value (mass t) R := by
  apply scale
  intro p
  rw [spread_mass]
  simp only [mass,Prod.fst_swap,Prod.snd_swap,add_comm]

/-- Compose over a list of orders, retaining all previous zero constraints. -/
def enforce (a : ℕ) (t : ℝ) : List ℕ → Rows → Rows
  | [], R => R
  | k::K, R => transform a k t (enforce a t K R)

theorem enforce_valid (a : ℕ) {t : ℝ} (ht : 0 ≤ t) (K : List ℕ)
    {R : Rows} (h : Valid R) : Valid (enforce a t K R) := by
  induction K with
  | nil => exact h
  | cons k K ih => exact preserve_valid _ _ ht ih

theorem enforce_xlog (a : ℕ) (t : ℝ) (K : List ℕ)
    {R : Rows} (h : value (gap xlog t) R = 0) :
    value (gap xlog t) (enforce a t K R) = 0 := by
  induction K with
  | nil => exact h
  | cons k K ih => rw [enforce,transform_xlog,ih,mul_zero]

theorem enforce_power (a j : ℕ) (t : ℝ) (K : List ℕ) (R : Rows)
    (h : j ∈ K ∨ value (gap (power j) t) R = 0) :
    value (gap (power j) t) (enforce a t K R) = 0 := by
  induction K with
  | nil => simpa [enforce] using h
  | cons k K ih =>
    rw [enforce]
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|hj
      · exact kill _ _ _ _
      · rw [transform_power,ih (.inl hj),mul_zero]
    · rw [transform_power,ih (.inr h),mul_zero]

end MomentLift
