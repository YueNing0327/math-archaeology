import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Signed fixed-point intervals for closed-box certificates. All arithmetic
below is ordinary kernel arithmetic. A failed domain check propagates to
the outside of the expression. -/
namespace JointEntropy.Cert

def S : ℤ := 10^42
noncomputable def v (m : ℤ) : ℝ := (m : ℝ) / (S : ℝ)
theorem S_pos : (0:ℝ) < S := by norm_num [S]
theorem scale_pos : 0 < S := by norm_num [S]

structure I where
  lo : ℤ
  hi : ℤ
  ok : Bool := true

/-- All constants passed to q are thousandths. -/
def q (m : ℤ) : I := ⟨m * 10^39, m * 10^39, true⟩

def I.low (a : I) : I := ⟨a.lo, a.lo, a.ok⟩
def I.high (a : I) : I := ⟨a.hi, a.hi, a.ok⟩

def I.add (a b : I) : I := ⟨a.lo+b.lo, a.hi+b.hi, a.ok && b.ok⟩
def I.sub (a b : I) : I := ⟨a.lo-b.hi, a.hi-b.lo, a.ok && b.ok⟩
def I.neg (a : I) : I := ⟨-a.hi, -a.lo, a.ok⟩
def I.mul (a b : I) : I :=
  let m := a.lo*b.lo
  let n := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min m n) (min r s) / S, -(-max (max m n) (max r s) / S), a.ok && b.ok⟩
def I.inv (a : I) : I := ⟨S^2 / a.hi, -(-(S^2) / a.lo), a.ok && decide (0 < a.lo)⟩
def I.cap (a b : I) : I := ⟨min a.lo b.lo, min a.hi b.hi, a.ok && b.ok⟩

instance : Add I := ⟨I.add⟩
instance : Sub I := ⟨I.sub⟩
instance : Neg I := ⟨I.neg⟩
instance : Mul I := ⟨I.mul⟩
instance : Div I := ⟨fun a b => a * b.inv⟩

def I.pos (a : I) : Bool := a.ok && decide (0 < a.lo)
def I.le (a b : I) : Bool := a.ok && b.ok && decide (a.hi ≤ b.lo)
def I.lt (a b : I) : Bool := a.ok && b.ok && decide (a.hi < b.lo)

def I.Holds (a : I) (x : ℝ) : Prop := a.ok = true → v a.lo ≤ x ∧ x ≤ v a.hi

theorem holds_q (m : ℤ) : (q m).Holds ((m:ℝ)/1000) := by
  intro _
  simp only [q, v, S]
  push_cast
  constructor <;> apply le_of_eq <;> ring

theorem v_mono : Monotone v := by
  intro a b h
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) S_pos.le

theorem v_strict : StrictMono v := by
  intro a b h
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr h) S_pos

theorem I.Holds.pos {a : I} {x : ℝ} (hx : a.Holds x) (h : a.pos = true) : 0 < x := by
  simp only [I.pos, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (div_pos (Int.cast_pos.mpr h.2) S_pos).trans_le (hx h.1).1

theorem I.Holds.le {a b : I} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (h : a.le b = true) : x ≤ y := by
  simp only [I.le, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (hx h.1.1).2.trans ((v_mono h.2).trans (hy h.1.2).1)

theorem I.Holds.lt {a b : I} {x y : ℝ} (hx : a.Holds x) (hy : b.Holds y)
    (h : a.lt b = true) : x < y := by
  simp only [I.lt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (hx h.1.1).2.trans_lt ((v_strict h.2).trans_le (hy h.1.2).1)

theorem I.holds_low (a : I) : a.low.Holds (v a.lo) := fun _ => ⟨le_rfl, le_rfl⟩
theorem I.holds_high (a : I) : a.high.Holds (v a.hi) := fun _ => ⟨le_rfl, le_rfl⟩

end JointEntropy.Cert
