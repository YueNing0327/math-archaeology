import JointEntropy.HexGeoUT
import JointEntropy.HexGeoY

/-! The three chord bounds apply to a single smooth face. Choose a
maximizing endpoint at each step and charge its error once, keeping that
same face throughout. No curvature assertion is made for the envelope. -/
open Real Set
namespace JointEntropy.Hex.Eval

private theorem face_majorant {positive : Bool} {a k n R m u y t : ℝ}
    (hf : Face a k) (hn : 0 ≤ n) (hu : 0 ≤ u) :
    plot positive n R m u y t ≤ patch positive a k n R m u y t := by
  have he : a-k*shift y u ≤ max 0 (max (1.0472-0.52*shift y u)
      (1.0472-0.067-0.38*shift y u)) := by
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [zero_mul, sub_zero]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hd : sixD u y (shift y u) ≤ facet a k u y :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity)) _
  cases positive <;>
    simp only [plot, patch, pos, neg, Bool.false_eq_true, ite_true, ite_false] <;>
    linarith only [mul_le_mul_of_nonneg_left hd hn]

private theorem chord_endpoint {f : ℝ → ℝ} {c l r x : ℝ} (h : Chord c l r f)
    (hx : x ∈ Icc l r) :
    ∃ X, (X = l ∨ X = r) ∧ f x ≤ f X + c*(r-l)^2/8 := by
  have h' := h x hx
  rcases le_total (f l) (f r) with he | he
  · rw [max_eq_right he] at h'
    exact ⟨r, Or.inr rfl, h'⟩
  · rw [max_eq_left he] at h'
    exact ⟨l, Or.inl rfl, h'⟩

/-- The eight corner tests of six-small-geometry.md §3, including the
first strip l = R = 0 and boxes with a zero side length. -/
theorem eight {positive : Bool} {a k n R m u y t l r i j w z cap : ℝ}
    (hf : Face a k) (hn : 0 ≤ n) (hR : 0 ≤ R) (hm : m ∈ Icc 0 M)
    (hl : 0 ≤ l) (hr : r ≤ 0.6932) (hx : R=0 ∨ 0<l) (hi : 0 ≤ i)
    (hu : u ∈ Icc l r) (hy : y ∈ Icc i j) (ht : t ∈ Icc w z)
    (hc : ∀ U Y T : ℝ, (U=l ∨ U=r) → (Y=i ∨ Y=j) → (T=w ∨ T=z) →
      patch positive a k n R m U Y T + toll positive n (r-l) (j-i) (z-w) ≤ cap) :
    plot positive n R m u y t ≤ cap := by
  refine (face_majorant hf hn (hl.trans hu.1)).trans ?_
  obtain ⟨U,hU,h₁⟩ := chord_endpoint
    (chord_u (positive := positive) (t := t) hf hn hm (hi.trans hy.1) hR hx) hu
  have hU' : U ∈ Icc (0:ℝ) 0.6932 := by
    have h := hu.1.trans hu.2
    rcases hU with hU | hU
    · rw [hU]; exact ⟨hl,h.trans hr⟩
    · rw [hU]; exact ⟨hl.trans h,hr⟩
  obtain ⟨Y,hY,h₂⟩ := chord_endpoint
    (chord_y (positive := positive) (R := R) (t := t) hf hn hm hU' hi) hy
  obtain ⟨T,hT,h₃⟩ := chord_endpoint
    (chord_t (positive := positive) (a := a) (k := k) (R := R) (m := m)
      (u := U) (y := Y) hn) ht
  have h₄ := hc U Y T hU hY hT
  unfold toll at h₄
  linarith only [h₁,h₂,h₃,h₄]

end JointEntropy.Hex.Eval
