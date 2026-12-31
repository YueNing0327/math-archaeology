/- SPDX-License-Identifier: Apache-2.0
   Prefix rank certificates and the low-rank alternating obstruction.
   Formalization with OpenAI Codex. -/
import Word
import Mathlib.Tactic.NormNum

noncomputable section
namespace WordProbe
open scoped Classical
variable {V : Type*} {B : Blending V} {T : List V → ℚ}

/-- A factorization of the cut matrix through k scalar coordinates.
    Restriction to exact word lengths avoids any rank assumptions at other lengths. -/
def AtMost (T : List V → ℚ) (p q k : ℕ) : Prop :=
  ∃ f g : Fin k → List V → ℚ, ∀ u v : List V, u.length = p → v.length = q →
    T (u ++ v) = ∑ i, f i u * g i v

/-- Left-to-right positive rank budgets for each interior cut. -/
def Budget (T : List V → ℚ) (b : List ℕ) : Prop :=
  ∀ (l : List ℕ) (k : ℕ) (r : List ℕ), b = l ++ k::r →
    0 < k ∧ (k ≤ 2 → AtMost T (l.length+1) (r.length+1) k)

/-- Fix a prefix of the input. -/
lemma Budget.left {l r : List ℕ} (h : Budget T (l ++ r)) (w : List V)
    (hw : w.length = l.length) : Budget (fun z => T (w ++ z)) r := by
  intro a k c eq
  obtain ⟨pos,H⟩ := h (l++a) k c (by simp [eq])
  refine ⟨pos, ?_⟩
  intro hk
  obtain ⟨f,g,K⟩ := H hk
  refine ⟨fun i u => f i (w++u),g,?_⟩
  intro u v hu hv
  dsimp only
  rw [← List.append_assoc]
  exact K _ _ (by simp [hw,hu,add_assoc]) hv

/-- Fix a suffix of the input. -/
lemma Budget.right {l r : List ℕ} (h : Budget T (l ++ r)) (w : List V)
    (hw : w.length = r.length) : Budget (fun z => T (z ++ w)) l := by
  intro a k c eq
  obtain ⟨pos,H⟩ := h a k (c++r) (by simp [eq])
  refine ⟨pos, ?_⟩
  intro hk
  obtain ⟨f,g,K⟩ := H hk
  refine ⟨f,fun i v => g i (v++w),?_⟩
  intro u v hu hv
  dsimp only
  rw [List.append_assoc]
  exact K _ _ hu (by simp [hw,hv]; omega)

lemma AtMost.cross {p q : ℕ} (h : AtMost T p q 1) {x y u v : List V}
    (hx : x.length = p) (hy : y.length = q) (hu : u.length = p) (hv : v.length = q) :
    T (x++y) * T (u++v) = T (x++v) * T (u++y) := by
  obtain ⟨f,g,F⟩ := h
  rw [F _ _ hx hy,F _ _ hu hv,F _ _ hx hv,F _ _ hu hy]
  simp only [Fin.sum_univ_one]
  ring

/-- A zero diagonal for a bi-affine restriction forces antisymmetry. -/
lemma Affine.skew (h : Affine B T) (u v : List V)
    (zero : ∀ x, T (u ++ x :: x :: v) = 0) (x y : V) :
    T (u ++ x :: y :: v) + T (u ++ y :: x :: v) = 0 := by
  let m := B.mix (1/2) x y
  have hh : (1/2:ℚ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have h₀ := h u (m::v) x y (1/2) hh
  have h₁ := h (u++[x]) v x y (1/2) hh
  have h₂ := h (u++[y]) v x y (1/2) hh
  simp only [List.append_assoc,List.singleton_append] at h₁ h₂
  change T (u ++ m :: m :: v) = _ at h₀
  rw [zero m] at h₀
  rw [zero x] at h₁
  rw [zero y] at h₂
  unfold m at h₀
  linarith

/-- Every 3-by-3 minor vanishes under a width-two factorization. -/
lemma AtMost.minor {p q : ℕ} (h : AtMost T p q 2) {a b c x y z : List V}
    (ha : a.length=p) (hb : b.length=p) (hc : c.length=p)
    (hx : x.length=q) (hy : y.length=q) (hz : z.length=q) :
    T (a++x) * T (b++y) * T (c++z) +
      T (a++y) * T (b++z) * T (c++x) +
      T (a++z) * T (b++x) * T (c++y) =
    T (a++x) * T (b++z) * T (c++y) +
      T (a++y) * T (b++x) * T (c++z) +
      T (a++z) * T (b++y) * T (c++x) := by
  obtain ⟨F,G,H⟩ := h
  rw [H _ _ ha hx, H _ _ ha hy, H _ _ ha hz,
      H _ _ hb hx, H _ _ hb hy, H _ _ hb hz,
      H _ _ hc hx, H _ _ hc hy, H _ _ hc hz]
  simp only [Fin.sum_univ_two]
  ring

/-- At rank two one adjacent pair of the first three inputs can be merged.
    The original suffix can be kept unchanged. -/
theorem merge_three (h : Affine B T) {x y z : V} {r : List V}
    (nonzero : T (x::y::z::r) ≠ 0)
    (small : AtMost T 1 (r.length+2) 2) :
    ∃ a b : V, T (a::a::b::r) ≠ 0 ∨ T (a::b::b::r) ≠ 0 := by
  by_contra none
  have eq₁ (a b : V) : T (a::a::b::r) = 0 := by
    by_contra h'
    exact none ⟨a,b,Or.inl h'⟩
  have eq₂ (a b : V) : T (a::b::b::r) = 0 := by
    by_contra h'
    exact none ⟨a,b,Or.inr h'⟩
  have s₁ (a b c : V) : T (a::b::c::r) + T (b::a::c::r) = 0 :=
    h.skew [] (c::r) (fun d => eq₁ d c) a b
  have s₂ (a b c : V) : T (a::b::c::r) + T (a::c::b::r) = 0 :=
    h.skew [a] r (eq₂ a) b c
  have eq₃ (a b : V) : T (a::b::a::r) = 0 := by
    simpa [eq₂] using s₁ a b a
  have cyclic (a b c : V) : T (b::c::a::r) = T (a::b::c::r) := by
    linarith [s₁ a b c, s₂ b a c]
  have det := small.minor (a:=[x]) (b:=[y]) (c:=[z])
    (x:=y::z::r) (y:=z::x::r) (z:=x::y::r)
    rfl rfl rfl (by simp) (by simp) (by simp)
  simp only [List.singleton_append,eq₁,eq₃,zero_mul,mul_zero,add_zero] at det
  rw [cyclic x y z,cyclic y z x,cyclic x y z] at det
  exact mul_ne_zero (mul_ne_zero nonzero nonzero) nonzero det

end WordProbe
