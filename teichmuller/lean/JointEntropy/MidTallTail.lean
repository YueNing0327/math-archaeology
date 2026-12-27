import JointEntropy.Peak
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Unified mid-dimensional coefficients for the large-height tail z ≥ 32.
Both the n = 10 and the n ≥ 11 parameters are covered. The power estimates
work on all of [5,6.21], hence also on [5,6.07]. Only the auxiliary
power x uses η A, not the physical payment A or the overlap price A₀.
-/

noncomputable section
namespace JointEntropy
namespace MidTall

def gamma (p : ℝ) := 1 - 1/p
def x (p z : ℝ) := (0.818*11.48/z)^p
def tau (p z : ℝ) := (1/z)^p
def X (p z : ℝ) := (1+tau p z)^gamma p
def Y (p z : ℝ) := X p z / (1+x p z)^gamma p
def R (p z : ℝ) := (1+1/x p z)^(-gamma p)
def D (p z : ℝ) := 0.48*X p z + 0.52*Y p z
def h (p z : ℝ) := (X p z / z - tau p z)/gamma p
def h₂ (p z : ℝ) := 0.52*11.48*(1-R p z)*X p z/(gamma p*z)
def s (p z : ℝ) := 0.52*x p z*Y p z/0.818 - tau p z
def a (F p z : ℝ) := 1-F*h p z
def L (F p z : ℝ) := 1-9/8*F*h p z
def N (F p z : ℝ) := L F p z - 0.81*h₂ p z

variable {p z : ℝ}

/-- Bound the two powers by fifth powers. Their ratio stays under control
even when z tends to infinity. -/
theorem powers (hp : p ∈ Set.Icc (5:ℝ) 6.21) (hz : 32 ≤ z) :
    gamma p ∈ Set.Icc (0.8:ℝ) 0.84 ∧
    x p z ∈ Set.Ioc (0:ℝ) 0.0025 ∧
    0 ≤ tau p z ∧ tau p z ≤ 1/z ∧ 10000*tau p z ≤ x p z := by
  have hp0 : 0 < p := by linarith only [hp.1]
  have hz0 : 0 < z := by linarith only [hz]
  have hz1 : 1/z ≤ 1 := (div_le_one hz0).mpr (by linarith only [hz])
  have ht : 0 ≤ (1/z)^p := Real.rpow_nonneg (by positivity) _
  have hx0 : 0 < 0.818*11.48/z := by positivity
  have hx1 : 0.818*11.48/z ≤ 0.30 := (div_le_iff₀ hz0).mpr (by linarith only [hz])
  refine ⟨⟨?_, ?_⟩, ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩, ht, ?_, ?_⟩
  · unfold gamma
    rw [le_sub_comm, div_le_iff₀ hp0]
    linarith only [hp.1]
  · unfold gamma
    rw [sub_le_comm, le_div_iff₀ hp0]
    linarith only [hp.2]
  · calc
      x p z ≤ (0.818*11.48/z)^(5:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 (hx1.trans (by norm_num)) hp.1
      _ ≤ (0.30:ℝ)^(5:ℝ) := Real.rpow_le_rpow hx0.le hx1 (by norm_num)
      _ ≤ 0.0025 := by norm_num
  · exact Real.rpow_le_self_of_le_one (by positivity) hz1 (by linarith only [hp.1])
  · have hbig : (10000:ℝ) ≤ (0.818*11.48:ℝ)^p :=
      le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp.1)
    unfold x tau
    rw [show 0.818*11.48/z = 0.818*11.48*(1/z) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right hbig ht

/-- Keep the factor γ in Bernoulli; dropping it would not pay for the
logarithmic endpoint. -/
private theorem factors {γ x τ : ℝ} (hγ : γ ∈ Set.Icc (0.8:ℝ) 0.84)
    (hx : x ∈ Set.Ioc (0:ℝ) 0.0025) (ht : 0 ≤ τ) (htx : 10000*τ ≤ x) :
    let X := (1+τ)^γ
    let Y := X/(1+x)^γ
    1 ≤ X ∧ X < 1.001 ∧ 0.99 ≤ Y ∧ Y ≤ 1 ∧
      1 - (0.48*X+0.52*Y) ≤ 0.52*0.84*x*Y := by
  have hγ0 : 0 ≤ γ := by linarith only [hγ.1]
  have hγ1 : γ ≤ 1 := by linarith only [hγ.2]
  have hx0 := hx.1
  have hX : 1 ≤ (1+τ)^γ := Real.one_le_rpow (by linarith only [ht]) hγ0
  have hB : 0 < (1+x)^γ := by positivity
  have hB' : (1+x)^γ ≤ 1+0.84*x :=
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

private theorem heights {γ γ₀ X R τ : ℝ} (hz : 32 ≤ z)
    (hγ₀ : 0 < γ₀) (hγ : γ₀ ≤ γ) (hX : 1 ≤ X) (hX' : X ≤ 1.001)
    (hR : R ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1/z) :
    let h := (X/z-τ)/γ
    let h₂ := 0.52*11.48*(1-R)*X/(γ*z)
    0 ≤ h ∧ 0 ≤ h₂ ∧ h ≤ 1.001/(γ₀*32) ∧ h₂ ≤ 0.52*11.48*1.001/(γ₀*32) := by
  have hz0 : 0 < z := by linarith only [hz]
  have hγ0 := hγ₀.trans_le hγ
  have hX0 : 0 ≤ X := by linarith only [hX]
  have hden := mul_le_mul hγ hz (by norm_num) hγ0.le
  have hh : (X/z-τ)/γ ≤ 1.001/(γ₀*32) := by
    rw [div_le_iff₀ hγ0]
    refine (sub_le_self _ ht).trans ?_
    rw [div_le_iff₀ hz0]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < γ₀*32)]
    linarith only [hden, mul_le_mul_of_nonneg_right hX' (show 0 ≤ γ₀*32 by positivity)]
  have hh₂ : 0.52*11.48*(1-R)*X/(γ*z) ≤ 0.52*11.48*1.001/(γ₀*32) := by
    rw [div_le_iff₀ (mul_pos hγ0 hz0)]
    refine le_trans (b := 0.52*11.48*1.001) (by linarith only [hX', mul_nonneg hR.1 hX0]) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < γ₀*32)]
    exact mul_le_mul_of_nonneg_left hden (by norm_num)
  refine ⟨div_nonneg (sub_nonneg.mpr (ht'.trans
    (div_le_div_of_nonneg_right hX hz0.le))) hγ0.le, ?_, ?_, ?_⟩
  · have := sub_nonneg.mpr hR.2
    positivity
  · exact hh
  · exact hh₂

private theorem full_width {F a D x Y τ : ℝ} (hF : F ∈ Set.Icc (1:ℝ) 1.431)
    (ha : 0.94 ≤ a) (hD : 0.99 ≤ D)
    (hx : 0 < x) (hY : 0.99 ≤ Y) (htx : 10000*τ ≤ x)
    (hk : 1-D ≤ 0.52*0.84*x*Y) :
    let s := 0.52*x*Y/0.818 - τ
    0 < s ∧ demand F a D ≤ s := by
  have hF0 : 0 < F := by linarith only [hF.1]
  have hu : 0 < 1+a := by linarith only [ha]
  have hw : 0 < a+D := by linarith only [ha, hD]
  have hq := div_pos hu hw
  have hq' : (1+a)/(a+D) ≤ 1/0.99 := by
    rw [div_le_iff₀ hw]
    linarith only [ha, hD]
  have hxy := mul_le_mul_of_nonneg_left hY hx.le
  have hxy0 : 0 ≤ 0.52*0.84*x*Y := by linarith only [hxy, hx]
  constructor
  · norm_num at hxy ⊢
    linarith only [hxy, hx, htx]
  calc
    demand F a D ≤ F*(1+a)*((1+a)/(a+D)-1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (by positivity)
    _ = F*((1+a)/(a+D))*(1-D) := by field_simp; ring
    _ ≤ F*((1+a)/(a+D))*(0.52*0.84*x*Y) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ 1.431*(1/0.99)*(0.52*0.84*x*Y) := mul_le_mul_of_nonneg_right
      (mul_le_mul hF.2 hq' hq.le (by norm_num)) hxy0
    _ ≤ 0.52*x*Y/0.818 - τ := by
      norm_num at hxy ⊢
      linarith only [hxy, hx, htx]

end MidTall
open MidTall

/-- Larger F requires the higher exponent in the bound for N; taking the
worst F and the worst γ independently would lose N > 0.75. -/
theorem mid_tall_coefficients {F p z : ℝ} (hp : p ∈ Set.Icc (5:ℝ) 6.21) (hz : 32 ≤ z)
    (hF : F ∈ Set.Icc (1:ℝ) 1.431) (hpair : F ≤ 1.377 ∨ 6 ≤ p) :
    0 ≤ h p z ∧ 0 ≤ h₂ p z ∧ 0.94 < a F p z ∧ 0.75 < N F p z ∧
    0.98 < D p z ∧ D p z < 1.001 ∧ 0 < s p z ∧ demand F (a F p z) (D p z) ≤ s p z := by
  obtain ⟨hγ, hx, ht, ht', htx⟩ := powers hp hz
  obtain ⟨hX, hX', hY, hY', hk⟩ := factors hγ hx ht htx
  have hR : R p z ∈ Set.Icc (0:ℝ) 1 := by
    have hx0 := hx.1
    have h1 : 1 ≤ 1 + 1 / x p z := le_add_of_nonneg_right (by positivity)
    exact ⟨Real.rpow_nonneg (by linarith only [h1]) _,
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith only [hγ.1])⟩
  obtain ⟨hh, hh₂, hh', hh₂'⟩ := heights hz (by norm_num) hγ.1 hX hX'.le hR ht ht'
  have ha : 0.94 < a F p z := by
    unfold a h X
    linarith only [hh', mul_le_mul_of_nonneg_right hF.2 hh]
  have hN : 0.75 < N F p z := by
    unfold N L h h₂ X
    rcases hpair with hF' | hp'
    · linarith only [hh', hh₂', mul_le_mul_of_nonneg_right hF' hh]
    · have hg : 0.83 ≤ gamma p := by
        unfold gamma
        rw [le_sub_comm, div_le_iff₀ (by linarith only [hp'] : 0 < p)]
        linarith only [hp']
      obtain ⟨_, _, hh'', hh₂''⟩ := heights hz (by norm_num) hg hX hX'.le hR ht ht'
      linarith only [hh'', hh₂'', mul_le_mul_of_nonneg_right hF.2 hh]
  have hD : 0.99 ≤ D p z := by
    unfold D Y X
    linarith only [hX, hY]
  have hD' : D p z < 1.001 := by
    unfold D Y X
    linarith only [hX', hY']
  exact ⟨hh, hh₂, ha, hN, lt_of_lt_of_le (by norm_num) hD, hD',
    full_width hF ha.le hD hx.1 hY htx hk⟩

/-- The physical overlap is 2 log 2 / 0.173, not the auxiliary scale.
For the affine branch it suffices to charge 6(1-b), and for the
logarithmic branch it suffices to charge -1.5 log b. -/
theorem mid_tall_width {F a D N s b : ℝ} (hF : F ∈ Set.Icc (1:ℝ) 1.431)
    (ha : 0.94 ≤ a) (ha' : a ≤ 1) (hD : 0.98 ≤ D) (hD' : D ≤ 1.001)
    (hN : 0.75 ≤ N) (hs : 0 ≤ s) (hend : demand F a D ≤ s)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    max 0 (demand F a (D*b) -
      N*min (2*Real.log 2 / 0.173*(1-b)) (-2*Real.log b)) ≤ s := by
  have hF0 : 0 ≤ F := by linarith only [hF.1]
  have ha0 : 0 < a := by linarith only [ha]
  have hD0 : 0 ≤ D := by linarith only [hD]
  have hu : 0 < 1+a := by positivity
  have hw : F*(1+a) ≤ 1.431*2 := mul_le_mul hF.2 (by linarith only [ha']) hu.le (by norm_num)
  have hw' : 2*0.75 < F*(1+a) := by
    linarith only [mul_le_mul_of_nonneg_right hF.1 hu.le, ha]
  have hzero : demand F a 0 ≤ 6 := by
    have hq : (1+a)/a ≤ 3 := (div_le_iff₀ ha0).mpr (by linarith only [ha])
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu ha0)
    rw [demand, add_zero]
    refine (mul_le_mul_of_nonneg_left (show Real.log ((1+a)/a) ≤ 2 by
      linarith only [hlog, hq]) (mul_nonneg hF0 hu.le)).trans ?_
    linarith only [hw]
  have haff := affine_branch (K := 6) hF.1 ha0 hD0 le_rfl
    (show b ∈ Set.Icc (0:ℝ) 1 from ⟨hb.1.le, hb.2⟩)
  simp only [mul_zero, sub_zero, sub_self, mul_one] at haff
  have haff' := haff.trans (max_le (by linarith only [hzero, hs]) hend)
  have hsign : 0 ≤ 2*0.75*(a+0) - (F*(1+a)-2*0.75)*(D-0)*1 := by
    linarith only [ha, hD, mul_le_mul hw hD' hD0 (by norm_num)]
  have hlog := logBranch_right hF.1 ha0 hD0 le_rfl (by norm_num) hw'
    hb.1 hb.2 le_rfl hsign
  simp only [logBranch, Real.log_one, mul_zero, add_zero, mul_one] at hlog
  have hA : 8 ≤ 2*Real.log 2 / 0.173 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.173)]
    linarith only [Real.log_two_gt_d9]
  refine max_le hs ?_
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  have hN0 : 0 ≤ N := by linarith only [hN]
  rw [mul_min_of_nonneg _ _ hN0]
  refine le_min ?_ ?_
  · have hcoef := mul_le_mul hN hA (by norm_num) hN0
    linarith only [haff', mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hb.2)]
  · have hcost := mul_le_mul_of_nonneg_right hN (neg_nonneg.mpr (Real.log_nonpos hb.1.le hb.2))
    linarith only [hlog, hcost, hend]

/-- The complete tail inequality (twelve.md (2)) for both parameter sets. -/
theorem mid_tall_tail {F p z b : ℝ} (hp : p ∈ Set.Icc (5:ℝ) 6.21) (hz : 32 ≤ z)
    (hF : F ∈ Set.Icc (1:ℝ) 1.431) (hpair : F ≤ 1.377 ∨ 6 ≤ p)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    max 0 (demand F (a F p z) (D p z*b) -
      N F p z * min (2*Real.log 2 / 0.173*(1-b)) (-2*Real.log b)) ≤ s p z := by
  obtain ⟨hh, _, ha, hN, hD, hD', hs, hend⟩ := mid_tall_coefficients hp hz hF hpair
  have ha' : a F p z ≤ 1 := sub_le_self _ (mul_nonneg (zero_le_one.trans hF.1) hh)
  exact mid_tall_width hF ha.le ha' hD.le hD'.le hN.le hs.le hend hb

theorem mid_tall_ten {p z b : ℝ} (hp : p ∈ Set.Icc (6.208:ℝ) 6.21) (hz : 32 ≤ z)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    max 0 (demand 1.431 (a 1.431 p z) (D p z*b) -
      N 1.431 p z * min (2*Real.log 2 / 0.173*(1-b)) (-2*Real.log b)) ≤ s p z :=
  mid_tall_tail ⟨by linarith only [hp.1], hp.2⟩ hz (by norm_num)
    (Or.inr (by linarith only [hp.1])) hb

theorem mid_tall_eleven {p z b : ℝ} (hp : p ∈ Set.Icc (5:ℝ) 6.07) (hz : 32 ≤ z)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    max 0 (demand 1.377 (a 1.377 p z) (D p z*b) -
      N 1.377 p z * min (2*Real.log 2 / 0.173*(1-b)) (-2*Real.log b)) ≤ s p z :=
  mid_tall_tail ⟨hp.1, by linarith only [hp.2]⟩ hz (by norm_num) (Or.inl le_rfl) hb

end JointEntropy
end
