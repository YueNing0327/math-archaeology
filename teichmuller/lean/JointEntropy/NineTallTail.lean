import JointEntropy.NineBridge
import JointEntropy.NineTallDefs
import JointEntropy.MidTallTail

/-! The unbounded large-height tail of nine.md §3, in the scaled
variables. All estimates retain the same variable z and exponent p. -/

noncomputable section
namespace JointEntropy.Nine.Tall

variable {p z : ℝ}

/-- Bound the two powers by fifth powers. Their ratio stays under control
even when z tends to infinity. -/
theorem powers (hp : p ∈ Set.Icc (6.409:ℝ) 6.410) (hz : 64 ≤ z) :
    gamma p ∈ Set.Icc (0.84:ℝ) 0.845 ∧
    x p z ∈ Set.Ioc (0:ℝ) 0.0025 ∧
    0 ≤ tau p z ∧ tau p z ≤ 1/z ∧ 10000*tau p z ≤ x p z := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hz0 : 0 < z := by linarith only [hz]
  have hz1 : 1/z ≤ 1 := (div_le_one hz0).mpr (by linarith only [hz])
  have ht : 0 ≤ (1/z)^p := Real.rpow_nonneg (by positivity) _
  have hx0 : 0 < 0.77*12.24/z := by positivity
  have hx1 : 0.77*12.24/z ≤ 0.30 := (div_le_iff₀ hz0).mpr (by linarith only [hz])
  refine ⟨⟨?_, ?_⟩, ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩, ht, ?_, ?_⟩
  · unfold gamma
    rw [le_sub_comm, div_le_iff₀ hp0]
    linarith only [hp.1]
  · unfold gamma
    rw [sub_le_comm, le_div_iff₀ hp0]
    linarith only [hp.2]
  · calc
      x p z ≤ (0.77*12.24/z)^(5:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 (hx1.trans (by norm_num)) (by linarith only [hp.1])
      _ ≤ (0.30:ℝ)^(5:ℝ) := Real.rpow_le_rpow hx0.le hx1 (by norm_num)
      _ ≤ 0.0025 := by norm_num
  · exact Real.rpow_le_self_of_le_one (by positivity) hz1 (by linarith only [hp.1])
  · have hbig : (10000:ℝ) ≤ (0.77*12.24:ℝ)^p :=
      le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hp.1] : (5:ℝ) ≤ p))
    unfold x tau
    rw [show 0.77*12.24/z = 0.77*12.24*(1/z) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right hbig ht

/-- Keep the factor γ in Bernoulli; dropping it would not pay for the
logarithmic endpoint. -/
private theorem factors {γ x τ : ℝ} (hγ : γ ∈ Set.Icc (0.84:ℝ) 0.845)
    (hx : x ∈ Set.Ioc (0:ℝ) 0.0025) (ht : 0 ≤ τ) (htx : 10000*τ ≤ x) :
    let X := (1+τ)^γ
    let Y := X/(1+x)^γ
    1 ≤ X ∧ X < 1.001 ∧ 0.99 ≤ Y ∧ Y ≤ 1 ∧
      1 - (0.585*X+0.415*Y) ≤ 0.415*0.845*x*Y := by
  have hγ0 : 0 ≤ γ := by linarith only [hγ.1]
  have hγ1 : γ ≤ 1 := by linarith only [hγ.2]
  have hx0 := hx.1
  have hX : 1 ≤ (1+τ)^γ := Real.one_le_rpow (by linarith only [ht]) hγ0
  have hB : 0 < (1+x)^γ := by positivity
  have hB' : (1+x)^γ ≤ 1+0.845*x :=
    (rpow_one_add_le_one_add_mul_self (by linarith only [hx0]) hγ0 hγ1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hγ.2 hx0.le) 1)
  have hY : 0.99 ≤ (1+τ)^γ / (1+x)^γ := by
    rw [le_div_iff₀ hB]
    linarith only [hX, hB', hx.2]
  refine ⟨hX, ?_, hY, ?_, ?_⟩
  · refine (Real.rpow_le_self_of_one_le (by linarith only [ht]) hγ1).trans_lt ?_
    linarith only [htx, hx.2]
  · rw [div_le_iff₀ hB, one_mul]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [ht, htx]) hγ0
  · have h := mul_le_mul_of_nonneg_left hB' (show 0 ≤ (1+τ)^γ / (1+x)^γ from
      le_trans (by norm_num) hY)
    rw [div_mul_cancel₀ _ hB.ne'] at h
    linarith only [h, hX]

private theorem heights {γ γ₀ X R τ : ℝ} (hz : 64 ≤ z)
    (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hX : 1 ≤ X) (hX' : X ≤ 1.001)
    (hR : R ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1/z) :
    let h := (X/z-τ)/γ
    let h₂ := 0.415*12.24*(1-R)*X/(γ*z)
    0 ≤ h ∧ 0 ≤ h₂ ∧ h ≤ 1.001/(γ₀*64) ∧ h₂ ≤ 0.415*12.24*1.001/(γ₀*64) := by
  have hz0 : 0 < z := by linarith only [hz]
  have hγ0 := hγ₀.trans_le hγ
  have hX0 : 0 ≤ X := by linarith only [hX]
  have hden := mul_le_mul hγ hz (by norm_num) hγ0.le
  have hh : (X/z-τ)/γ ≤ 1.001/(γ₀*64) := by
    rw [div_le_iff₀ hγ0]
    refine (sub_le_self _ ht).trans ?_
    rw [div_le_iff₀ hz0]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < γ₀*64)]
    linarith only [hden, mul_le_mul_of_nonneg_right hX' (show 0 ≤ γ₀*64 by positivity)]
  have hh₂ : 0.415*12.24*(1-R)*X/(γ*z) ≤ 0.415*12.24*1.001/(γ₀*64) := by
    rw [div_le_iff₀ (mul_pos hγ0 hz0)]
    refine le_trans (b := 0.415*12.24*1.001) (by linarith only [hX', mul_nonneg hR.1 hX0]) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < γ₀*64)]
    exact mul_le_mul_of_nonneg_left hden (by norm_num)
  refine ⟨div_nonneg (sub_nonneg.mpr (ht'.trans
    (div_le_div_of_nonneg_right hX hz0.le))) hγ0.le, ?_, ?_, ?_⟩
  · have := sub_nonneg.mpr hR.2
    positivity
  · exact hh
  · exact hh₂

private theorem full_width {F a D x Y τ : ℝ} (hF : F ∈ Set.Icc (1:ℝ) 1.506)
    (ha : 0.94 ≤ a) (hD : 0.99 ≤ D)
    (hx : 0 < x) (hY : 0.99 ≤ Y) (htx : 10000*τ ≤ x)
    (hk : 1-D ≤ 0.415*0.845*x*Y) :
    let s := 0.415*x*Y/0.77 - τ
    0 < s ∧ demand F a D ≤ s := by
  have hF0 : 0 < F := by linarith only [hF.1]
  have hu : 0 < 1+a := by linarith only [ha]
  have hw : 0 < a+D := by linarith only [ha, hD]
  have hq := div_pos hu hw
  have hq' : (1+a)/(a+D) ≤ 1/0.99 := by
    rw [div_le_iff₀ hw]
    linarith only [ha, hD]
  have hxy := mul_le_mul_of_nonneg_left hY hx.le
  have hxy0 : 0 ≤ 0.415*0.845*x*Y := by linarith only [hxy, hx]
  constructor
  · norm_num at hxy ⊢
    linarith only [hxy, hx, htx]
  calc
    demand F a D ≤ F*(1+a)*((1+a)/(a+D)-1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (by positivity)
    _ = F*((1+a)/(a+D))*(1-D) := by field_simp; ring
    _ ≤ F*((1+a)/(a+D))*(0.415*0.845*x*Y) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ 1.506*(1/0.99)*(0.415*0.845*x*Y) := mul_le_mul_of_nonneg_right
      (mul_le_mul hF.2 hq' hq.le (by norm_num)) hxy0
    _ ≤ 0.415*x*Y/0.77 - τ := by
      norm_num at hxy ⊢
      linarith only [hxy, hx, htx]

theorem coefficients (hp : p ∈ Set.Icc (6.409:ℝ) 6.410) (hz : 64 ≤ z) :
    0 ≤ h p z ∧ 0 ≤ h₂ p z ∧ 0.97 < a 1.506 p z ∧ 0.88 < N 1.506 p z ∧
    0.841*h₂ p z < 0.65*L 1.506 p z ∧ 0.99 ≤ D p z ∧ D p z < 1.001 ∧
    0 < s p z ∧ demand 1.506 (a 1.506 p z) (D p z) ≤ s p z := by
  obtain ⟨hγ,hx,ht,ht',htx⟩ := powers hp hz
  obtain ⟨hX,hX',hY,hY',hk⟩ := factors hγ hx ht htx
  have hR : R p z ∈ Set.Icc (0:ℝ) 1 := by
    have hx0 := hx.1
    have h1 : 1 ≤ 1 + 1 / x p z := le_add_of_nonneg_right (by positivity)
    exact ⟨Real.rpow_nonneg (by linarith only [h1]) _,
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith only [hγ.1])⟩
  obtain ⟨hh, hh₂, hh', hh₂'⟩ := heights hz (by norm_num) hγ.1 hX hX'.le hR ht ht'
  have ha : 0.97 < a 1.506 p z := by
    unfold a h X
    linarith only [hh']
  have hN : 0.88 < N 1.506 p z := by
    unfold N L h h₂ X
    linarith only [hh', hh₂']
  have hL : 0.841*h₂ p z < 0.65*L 1.506 p z := by
    unfold L h h₂ X
    linarith only [hh', hh₂']
  have hD : 0.99 ≤ D p z := by
    unfold D Y X
    linarith only [hX, hY]
  have hD' : D p z < 1.001 := by
    unfold D Y X
    linarith only [hX', hY']
  exact ⟨hh, hh₂, ha, hN, hL, hD, hD',
    full_width (by norm_num) (by linarith only [ha]) hD hx.1 hY htx hk⟩


/-- The demand is linear in F. After rescaling to F = 1.431, the
coefficient .88 still pays .75, and the overlap price dominates the
old one on the whole width interval. -/
theorem width {a D N s b : ℝ}
    (ha : 0.97 ≤ a) (ha' : a ≤ 1) (hD : 0.99 ≤ D) (hD' : D ≤ 1.001)
    (hN : 0.88 ≤ N) (hs : 0 ≤ s) (hend : demand 1.506 a D ≤ s)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    max 0 (demand 1.506 a (D*b) - N*cap rho b) ≤ s := by
  let k : ℝ := 1.431 / 1.506
  have hk : 0 < k := by unfold k; norm_num
  have hd (t : ℝ) : demand 1.431 a t = k*demand 1.506 a t := by
    unfold k demand
    ring
  have h' := mid_tall_width (F := 1.431) (N := k*N) (s := k*s)
    (by norm_num) (by linarith only [ha]) ha' (by linarith only [hD]) hD'
    (by unfold k; linarith only [hN]) (mul_nonneg hk.le hs)
    ((hd D).trans_le (mul_le_mul_of_nonneg_left hend hk.le)) hb
  have hcap : min (2*Real.log 2/0.173*(1-b)) (-2*Real.log b) ≤ cap rho b := by
    rw [cap, rho, JointEntropy.price, one_div, one_div, inv_inv]
    refine min_le_min (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hb.2)) le_rfl
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 0.173)]
    linarith only [Real.log_pos (by norm_num : (1:ℝ) < 2)]
  rw [hd] at h'
  refine max_le hs ((mul_le_mul_iff_right₀ hk).mp ?_)
  linarith only [(max_le_iff.mp h').2, mul_le_mul_of_nonneg_left hcap
    (mul_nonneg hk.le (by linarith only [hN] : 0 ≤ N))]

end JointEntropy.Nine.Tall

namespace JointEntropy.Nine

theorem tall_tail {p z b : ℝ} (hp : p ∈ Set.Icc (6.409:ℝ) 6.410) (hz : 64 ≤ z)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) : Large p z b := by
  obtain ⟨hh,hh₂,ha,hN,hL,hD,hD',hs,hend⟩ := Tall.coefficients hp hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficients_eq (by linarith only [hp.1] : 1 < p)
    (by linarith only [hz] : 0 < z)
  simp only [Large,h₁,h₂,h₃,h₄]
  have ha' : Tall.a 1.506 p z ≤ 1 := sub_le_self _ (mul_nonneg (by norm_num) hh)
  have hbound : 0.88 ≤ (if b ≤ 1/4 then Tall.N 1.506 p z else Tall.L 1.506 p z) := by
    split
    · exact hN.le
    · unfold Tall.N at hN
      linarith only [hN,hh₂]
  exact ⟨lt_trans (by norm_num) ha, lt_trans (by norm_num) hN, hL,
    Tall.width ha.le ha' hD hD'.le hbound hs.le hend hb⟩

end JointEntropy.Nine
end
