import JointEntropy.HexEvalIncomeDefs
import JointEntropy.HexEvalHeight
import JointEntropy.NineCheckShortReal

/-! Proof for the short-height gains check. Two extremal secants
enclose the first height; the income uses the exact canceled formula. -/
namespace JointEntropy.Hex.Eval.Check
open Set JointEntropy.Cert

private theorem ratio_anti {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    (1-y)/y ≤ (1-x)/x := by
  rw [div_le_div_iff₀ (hx.trans_le h) hx]
  linarith only [h]

private theorem one_h : (q 1000).Holds 1 := by convert holds_q 1000 using 1; norm_num
private theorem share_h : (q 650).Holds 0.65 := by convert holds_q 650 using 1; norm_num
private theorem scale_h : (q 11700).Holds 11.70 := by convert holds_q 11700 using 1; norm_num
private theorem rest_h : (q 350).Holds (1-0.65) := by convert holds_q 350 using 1; norm_num

theorem gains_sound {Z P L U d a : Cert.I} {p z l r D₀ a₀ : ℝ} {h : List Cert.I}
    (hz : Z.Holds z) (hp : P.Holds p) (hl : L.Holds l) (hr : U.Holds r)
    (hd : d.Holds D₀) (ha : a.Holds a₀) (hp' : 1 < p) (hz' : 0 < z)
    (hc : gains Z P L U d a h = true) :
    0 < H₁ p z ∧ g p z ∈ Icc l r ∧ D₀ ≤ D p z ∧ a₀ ≤ S p z / H₁ p z := by
  let one := q 1000
  let γ := one-one/P
  let W := Z.pow P (hint h 0)
  let X := (one+one/W).pow γ (hint h 1)
  let H := ((one+W.low).pow γ.high (hint h 2)-one)/(W.low*γ.high)
  let T := ((one+W.high).pow γ.low (hint h 3)-one)/(W.high*γ.low)
  let A := q 650*q 11700
  let pay := A*γ+(A-one)*γ/((one+W).pow γ (hint h 4)-one)
  change (W.pos && γ.low.pos && T.pos && L.le ((one-H)/H) && ((one-T)/T).le U &&
    d.le (q 350*X) && a.le pay) = true at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hW,hγ⟩,hT⟩,hL⟩,hU⟩,hD⟩,ha'⟩ := hc
  have ho : one.Holds 1 := one_h
  have hG : γ.Holds (midShortGamma p) := ho.sub (ho.div hp)
  have hZ : W.Holds (z^p) := hz.pow hp _
  have hX : X.Holds (Hex.X p z) := (ho.add (ho.div hZ)).pow hG _
  have hH' := (((ho.add W.holds_low).pow γ.holds_high (hint h 2)).sub ho).div
    (W.holds_low.mul γ.holds_high)
  have hT' := (((ho.add W.holds_high).pow γ.holds_low (hint h 3)).sub ho).div
    (W.holds_high.mul γ.holds_low)
  have hZmem := hZ ((Bool.and_eq_true _ _).mp hW).1
  have hGmem := hG ((Bool.and_eq_true _ _).mp hγ).1
  have hupper := Cert.short_h_upper hp' hz' (W.holds_low.pos hW) hZmem.1 hGmem.2
  have hlower := Nine.Check.short_H₁_lower hp' hz' hZmem.2 (γ.holds_low.pos hγ) hGmem.1
  have he : Nine.H₁ p z = H₁ p z := h₁_eq hp' hz'
  rw [he] at hlower
  rw [h₁_eq hp' hz'] at hupper
  have hh := (h₁_mem hp' hz').1
  refine ⟨hh, ⟨?_,?_⟩, hd.le (rest_h.mul hX) hD, ?_⟩
  · exact (hl.le ((ho.sub hH').div hH') hL).trans (ratio_anti hh hupper)
  · exact (ratio_anti (hT'.pos hT) hlower).trans (((ho.sub hT').div hT').le hr hU)
  · rw [income hp' hz']
    have hA : A.Holds (0.65*11.70) := share_h.mul scale_h
    exact ha.le ((hA.mul hG).add (((hA.sub ho).mul hG).div
      (((ho.add hZ).pow hG (hint h 4)).sub ho))) ha'

end JointEntropy.Hex.Eval.Check
