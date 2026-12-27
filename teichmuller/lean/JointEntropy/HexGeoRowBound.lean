import JointEntropy.HexGeoRows
import JointEntropy.HexGeoTails
import JointEntropy.HexGeoTest

/-! Interpolate the two endpoint certificates of a row and then extend
the resulting estimate from the compact rectangle to the whole scene. -/

namespace JointEntropy.Hex.Eval.Check
open Set JointEntropy.Cert
open JointEntropy.Hex.ReserveMid (zero)

private theorem tiled_rectangle {p : Bool} {N R M₁ B U : I} {n r m b u : ℝ}
    (h : Tiled p N R M₁ B U (bounds 0 2000) (road p))
    (hn : N.Holds n) (hr : R.Holds r) (hm : M₁.Holds m) (hb : B.Holds b)
    (hn' : 0 ≤ n) (hr' : 0 ≤ r) (hm' : m ∈ Icc 0 M) (hu : U.Holds u) :
    ∀ y ∈ Icc (0:ℝ) 2, ∀ t ∈ Icc (0:ℝ) 3, plot p n r m u y t ≤ b := by
  intro y hy t ht
  have hY : (bounds 0 2000).Holds y := bounds_holds (by norm_num; exact hy)
  cases p with
  | false =>
    have hT : (bounds 0 3000).Holds t := bounds_holds (by norm_num; exact ht)
    exact h.bound hn hr hm hb hn' hr' hm' hu hY hT
  | true =>
    exact h.bound (t := 0) hn hr hm hb hn' hr' hm' hu hY zero

private theorem plot_affine (p : Bool) (n R m u y t : ℝ) :
    plot p n R m u y t =
      ((9-n)*plot p 0 R m u y t + n*plot p 9 R m u y t) / 9 := by
  cases p <;> simp [plot, pos, neg] <;> ring

/-- A row certified at n = 0 and n = 9 bounds the unrounded geometry
at every n in between, including scenes outside the tiled rectangle. -/
theorem Row.bound {r : Row} {s : Scene} {N : Cert.I} {n m R : ℝ}
    (ha : r.Safe) (hp : r.tagged = s.positive) (hf : r.first ≤ r.last)
    (hr : r.R.Holds R) (hm : r.m.Holds m) (hn : N.Holds n)
    (hm' : m ∈ Icc 0 M) (hn' : n ∈ Icc 0 9) (hr' : R ∈ Icc 0 2)
    (hw : s.positive = true → R ≤ 1) (hu : (band r.idx).Holds s.u) :
    ∃ B, (r.ceiling N).Holds B ∧ s.geometry n R m ≤ B := by
  have nine : (q 9000).Holds 9 := by convert holds_q 9000 using 1; norm_num
  let α := (r.first:ℝ)/1000
  let β := (r.last:ℝ)/1000
  refine ⟨((9-n)*α+n*β)/9,
    (((nine.sub hn).mul (holds_q r.first)).add (hn.mul (holds_q r.last))).div nine, ?_⟩
  obtain ⟨hfirst,hlast⟩ := ha
  rw [hp] at hfirst hlast
  have h0 := tiled_rectangle hfirst zero hr hm (holds_q r.first) le_rfl hr'.1 hm' hu
  have h9 := tiled_rectangle hlast nine hr hm (holds_q r.last) (by norm_num) hr'.1 hm' hu
  have hu' : s.u ∈ Icc 0 0.6932 :=
    ⟨s.hu.1,s.hu.2.trans (by linarith only [Real.log_two_lt_d9])⟩
  have ht : s.positive = false → 0 ≤ s.t := by
    intro he
    have h := s.sign
    rw [he] at h
    exact h
  refine plot_bound hn'.1 hr' hw hm' hu' s.hy ht ?_ ?_
  · intro y hy t ht'
    rw [plot_affine]
    exact div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_left (h0 y hy t ht') (sub_nonneg.mpr hn'.2))
      (mul_le_mul_of_nonneg_left (h9 y hy t ht') hn'.1)) (by norm_num)
  · intro t ht'
    refine (h0 0 (by norm_num) t ht').trans ?_
    have hab : α ≤ β :=
      div_le_div_of_nonneg_right (by exact_mod_cast hf) (by norm_num)
    change α ≤ ((9-n)*α+n*β)/9
    linarith only [mul_le_mul_of_nonneg_left hab hn'.1]

end JointEntropy.Hex.Eval.Check
