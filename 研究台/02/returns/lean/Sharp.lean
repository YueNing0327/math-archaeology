/-
SPDX-License-Identifier: Apache-2.0
A single letter attains the stopping length for every positive hidden dimension.
-/
import Window

open Module LinearMap
namespace HiddenReturns.Delay
noncomputable section

abbrev Space (h : ℕ) := ZMod (h+1) → ℂ

/-- Observe just the origin of a cycle. -/
def keep (h : ℕ) : End ℂ (Space h) where
  toFun f i := if i = 0 then f 0 else 0
  map_add' x y := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_smul' c x := by ext i; by_cases hi : i = 0 <;> simp [hi]

/-- Advance by one site. -/
def shift (h : ℕ) (_ : Unit) : End ℂ (Space h) where
  toFun f i := f (i+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem keep_apply (h : ℕ) (f : Space h) (i : ZMod (h+1)) :
    keep h f i = if i = 0 then f 0 else 0 := rfl

theorem proj (h : ℕ) : keep h * keep h = keep h := by
  ext f i
  simp [keep_apply]

theorem dim (h : ℕ) : finrank ℂ (LinearMap.ker (keep h)) = h := by
  let e : Space h →ₗ[ℂ] ℂ := LinearMap.proj 0
  have he : Function.Surjective e := fun z => ⟨fun _ => z, rfl⟩
  have heq : LinearMap.ker (keep h) = LinearMap.ker e := by
    ext f
    simp only [LinearMap.mem_ker]
    change keep h f = 0 ↔ f 0 = 0
    constructor
    · intro eq
      simpa [keep_apply] using congrFun eq 0
    · intro eq
      ext i
      simp [keep_apply, eq]
  have fact := LinearMap.finrank_range_add_finrank_ker e
  rw [LinearMap.range_eq_top.mpr he, finrank_top, finrank_self, finrank_pi, ZMod.card] at fact
  rw [heq]
  omega

theorem delayed (h : ℕ) (w : List Unit) (f : Space h) (i : ZMod (h+1)) :
    raw (shift h) w f i = f (i + w.length) := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    rw [raw_cons,mul_apply_eq_comp]
    change raw (shift h) w f (i+1) = f _
    rw [ih, List.length_cons, Nat.cast_add, Nat.cast_one]
    congr 1
    abel

theorem positive_zero (h : ℕ) {w : List Unit} (pos : 1 ≤ w.length) (short : w.length ≤ h) :
    keep h * raw (shift h) w * keep h = 0 := by
  have nz : (w.length : ZMod (h+1)) ≠ 0 :=
    fun z => by
      have := Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).mp z)
      omega
  ext f i
  simp [keep_apply, delayed, nz]

theorem erased {h : ℕ} (hh : 0 < h) (a : Unit) (w : List Unit) :
    steps (keep h) (shift h) (a::w) = 0 := by
  have eq := positive_zero h (w:=[a]) (by simp) (by simpa)
  simp only [raw_cons, raw_nil, mul_one] at eq
  rw [steps,eq,zero_mul]

theorem sharp (h : ℕ) (hh : 0 < h) :
    keep h * keep h = keep h ∧ finrank ℂ (LinearMap.ker (keep h)) = h ∧
    Checked (keep h) (shift h) h ∧
    ∀ w : List Unit, w.length = h+1 → ¬Good (keep h) (shift h) w := by
  refine ⟨proj h, dim h, ?_, ?_⟩
  · intro w hw
    cases w with
    | nil => exact good_nil _ _ (proj h)
    | cons a w =>
      unfold Good
      rw [erased hh,positive_zero _ (by simp) hw]
  · intro w hw
    cases w with
    | nil => simp at hw
    | cons a w =>
      intro bad
      unfold Good at bad
      rw [erased hh] at bad
      have z : ((a::w).length : ZMod (h+1)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (by rw [hw])
      have obs : (keep h * raw (shift h) (a::w) * keep h) (fun _ => 1) 0 = 0 :=
        congrArg (fun F : End ℂ (Space h) => F (fun _ => 1) 0) bad
      rw [mul_apply_eq_comp,mul_apply_eq_comp,keep_apply,ite_eq_left rfl,delayed,
          zero_add,z,keep_apply,ite_eq_left rfl] at obs
      exact one_ne_zero obs

end
end HiddenReturns.Delay
