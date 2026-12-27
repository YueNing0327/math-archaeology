import JointEntropy.BudgetDefs

/-!
Physical coefficients for the tail z ≥ 20 in seven-next.md §4.
Here η = 0.55, A = 11.14, α = 0.70, F = 1.776.
-/
noncomputable section
namespace JointEntropy

def tailGamma (p : ℝ) := 1 - 1 / p
def tailXsmall (p z : ℝ) := (0.55 * 11.14 / z) ^ p
def tailTau (p z : ℝ) := (1 / z) ^ p
def tailX (p z : ℝ) := (1 + tailTau p z) ^ tailGamma p
def tailY (p z : ℝ) := tailX p z / (1 + tailXsmall p z) ^ tailGamma p
def tailR (p z : ℝ) := (1 + 1 / tailXsmall p z) ^ (-tailGamma p)
def tailD (p z : ℝ) := 0.30 * tailX p z + 0.70 * tailY p z
def tailH (p z : ℝ) := (tailX p z / z - tailTau p z) / tailGamma p
def tailH₂ (p z : ℝ) :=
  0.70 * 11.14 * (1 - tailR p z) * tailX p z / (tailGamma p * z)
def tailS (p z : ℝ) := 0.70 * tailXsmall p z * tailY p z / 0.55 - tailTau p z
def tailA (p z : ℝ) := 1 - 1.776 * tailH p z
def tailLstar (p z : ℝ) := 1 - 9/8 * 1.776 * tailH p z

variable {p z : ℝ}

/-- The ratio τ/x is small uniformly, including arbitrarily large z. -/
private theorem tail_powers (hp : p ∈ Set.Icc (7.140:ℝ) 7.141) (hz : 20 ≤ z) :
    tailGamma p ∈ Set.Icc (0.85:ℝ) 0.86 ∧
    tailXsmall p z ∈ Set.Ioc (0:ℝ) 0.001 ∧
    0 ≤ tailTau p z ∧ tailTau p z ≤ 1 / z ∧
    1000 * tailTau p z ≤ tailXsmall p z := by
  have hp7 : (7 : ℝ) ≤ p := by linarith only [hp.1]
  have hp0 : 0 < p := by linarith only [hp7]
  have hz0 : 0 < z := by linarith only [hz]
  have hz1 : 1 / z ≤ 1 := by rw [div_le_iff₀ hz0]; linarith only [hz]
  have ht : 0 ≤ (1 / z)^p := Real.rpow_nonneg (by positivity) _
  have hx0 : 0 < 0.55 * 11.14 / z := by positivity
  have hx1 : 0.55 * 11.14 / z ≤ 0.31 := by rw [div_le_iff₀ hz0]; linarith only [hz]
  refine ⟨⟨?_, ?_⟩, ⟨Real.rpow_pos_of_pos hx0 _, ?_⟩, ht, ?_, ?_⟩
  · unfold tailGamma
    rw [le_sub_comm, div_le_iff₀ hp0]
    linarith only [hp7]
  · unfold tailGamma
    rw [sub_le_comm, le_div_iff₀ hp0]
    linarith only [hp.2]
  · calc
      tailXsmall p z ≤ (0.55 * 11.14 / z) ^ (7:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 (hx1.trans (by norm_num)) hp7
      _ ≤ (0.31:ℝ) ^ (7:ℝ) := Real.rpow_le_rpow hx0.le hx1 (by norm_num)
      _ ≤ 0.001 := by
        rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        norm_num
  · exact Real.rpow_le_self_of_le_one (by positivity) hz1 (by linarith only [hp7])
  · have hbig : (1000 : ℝ) ≤ (0.55 * 11.14 : ℝ)^p := by
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp7)
      rw [show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    unfold tailXsmall tailTau
    rw [show 0.55 * 11.14 / z = 0.55 * 11.14 * (1 / z) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right hbig ht

private theorem tail_factors {γ x τ : ℝ}
    (hγ : γ ∈ Set.Icc (0.85:ℝ) 0.86) (hx : x ∈ Set.Ioc (0:ℝ) 0.001)
    (ht : 0 ≤ τ) (htx : 1000 * τ ≤ x) :
    let X := (1+τ)^γ
    let Y := X / (1+x)^γ
    1 ≤ X ∧ X ≤ 1.001 ∧ 0.998 ≤ Y ∧ Y ≤ 1 ∧
      1 - (0.30 * X + 0.70 * Y) ≤ 0.70 * x * Y := by
  have hγ0 : 0 ≤ γ := by linarith only [hγ.1]
  have hγ1 : γ ≤ 1 := by linarith only [hγ.2]
  have hx0 := hx.1
  have hX : 1 ≤ (1+τ)^γ := Real.one_le_rpow (by linarith only [ht]) hγ0
  have hB : 0 < (1+x)^γ := by positivity
  have hB' : (1+x)^γ ≤ 1+x := Real.rpow_le_self_of_one_le (by linarith only [hx0]) hγ1
  have hY : 0.998 ≤ (1+τ)^γ / (1+x)^γ := by
    rw [le_div_iff₀ hB]
    linarith only [hX, hB', hx.2]
  refine ⟨hX, ?_, hY, ?_, ?_⟩
  · refine (Real.rpow_le_self_of_one_le (by linarith only [ht]) hγ1).trans ?_
    linarith only [htx, hx.2]
  · rw [div_le_iff₀ hB, one_mul]
    exact Real.rpow_le_rpow (by positivity) (by linarith only [ht, htx]) hγ0
  · have h := mul_le_mul_of_nonneg_left hB' (show 0 ≤ (1+τ)^γ / (1+x)^γ from
      le_trans (by norm_num) hY)
    rw [div_mul_cancel₀ _ hB.ne'] at h
    linarith only [h, hX]

private theorem tail_heights {γ X R τ : ℝ}
    (hz : 20 ≤ z) (hγ : 0.85 ≤ γ) (hX : 1 ≤ X) (hX' : X ≤ 1.001)
    (hR : R ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) (ht' : τ ≤ 1/z) :
    let h := (X/z - τ)/γ
    let h₂ := 0.70 * 11.14 * (1-R) * X / (γ*z)
    0 ≤ h ∧ 0 ≤ h₂ ∧ 0.89 ≤ 1-1.776*h ∧ 0.88 ≤ 1-9/8*1.776*h ∧
      0.46 ≤ 0.88-0.90*h₂ := by
  have hz0 : 0 < z := by linarith only [hz]
  have hγ0 : 0 < γ := by linarith only [hγ]
  have hX0 : 0 ≤ X := by linarith only [hX]
  have hden := mul_le_mul hγ hz (by norm_num) hγ0.le
  have hh : (X/z - τ)/γ ≤ 1.001/(0.85*20) := by
    rw [div_le_iff₀ hγ0]
    refine (sub_le_self _ ht).trans ?_
    rw [div_le_iff₀ hz0]
    linarith only [hden, hX']
  refine ⟨div_nonneg (sub_nonneg.mpr (ht'.trans
    (div_le_div_of_nonneg_right hX hz0.le))) hγ0.le, ?_, ?_, ?_, ?_⟩
  · have := sub_nonneg.mpr hR.2
    positivity
  · linarith only [hh]
  · linarith only [hh]
  · have h₂ : 0.70 * 11.14 * (1-R) * X / (γ*z) ≤ 0.70 * 11.14 * 1.001 / (0.85*20) := by
      rw [div_le_iff₀ (mul_pos hγ0 hz0)]
      linarith only [hden, hX', mul_nonneg hR.1 hX0]
    linarith only [h₂]

/-- At b=1 the logarithmic demand must be paid by s alone.
The looser estimate k ≤ α x Y suffices since F η < 0.999 · 0.99.
Keeping the ratio positive avoids a separate sign test on k = 1-D. -/
private theorem tail_demand {a D x Y τ : ℝ} (ha : 0.89 ≤ a) (hD : 0.998 ≤ D)
    (hx : 0 ≤ x) (hY : 0.998 ≤ Y) (htx : 1000 * τ ≤ x)
    (hk : 1 - D ≤ 0.70 * x * Y) :
    let s := 0.70 * x * Y / 0.55 - τ
    0 ≤ s ∧ demand 1.776 a D ≤ s := by
  have hu : 0 < 1+a := by linarith only [ha]
  have hw : 0 < a+D := by linarith only [ha, hD]
  have hq := div_pos hu hw
  have hq' : (1+a)/(a+D) ≤ 1/0.99 := by
    rw [div_le_iff₀ hw]
    linarith only [ha, hD]
  have hxy := mul_le_mul_of_nonneg_left hY hx
  have hxy0 : 0 ≤ 0.70*x*Y := by linarith only [hxy, hx]
  constructor
  · norm_num at hxy ⊢
    linarith only [hxy, hx, htx]
  calc
    demand 1.776 a D ≤ 1.776 * (1+a) * ((1+a)/(a+D) - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (by positivity)
    _ = 1.776 * ((1+a)/(a+D)) * (1-D) := by
      field_simp
      ring
    _ ≤ 1.776 * ((1+a)/(a+D)) * (0.70*x*Y) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    _ ≤ 1.776 * (1/0.99) * (0.70*x*Y) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq' (by norm_num)) hxy0
    _ ≤ 0.70*x*Y/0.55 - τ := by
      norm_num at hxy ⊢
      linarith only [hxy, hx, htx]

theorem tail_coefficients (hp : p ∈ Set.Icc (7.140:ℝ) 7.141) (hz : 20 ≤ z) :
    0 ≤ tailH p z ∧ 0 ≤ tailH₂ p z ∧ 0.89 ≤ tailA p z ∧ 0.88 ≤ tailLstar p z ∧
    0.46 ≤ 0.88 - 0.90 * tailH₂ p z ∧ 0.998 ≤ tailD p z ∧ tailD p z ≤ 1.001 ∧
    0 ≤ tailS p z ∧ demand 1.776 (tailA p z) (tailD p z) ≤ tailS p z := by
  obtain ⟨hγ, hx, ht, ht', htx⟩ := tail_powers hp hz
  obtain ⟨hX, hX', hY, hY', hk⟩ := tail_factors hγ hx ht htx
  have hR : tailR p z ∈ Set.Icc (0:ℝ) 1 := by
    have hx0 := hx.1
    have h1 : 1 ≤ 1 + 1 / tailXsmall p z := le_add_of_nonneg_right (by positivity)
    exact ⟨Real.rpow_nonneg (by linarith only [h1]) _,
      Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith only [hγ.1])⟩
  obtain ⟨hh, hh₂, ha, hL, hN⟩ := tail_heights hz hγ.1 hX hX' hR ht ht'
  have hD : 0.998 ≤ tailD p z := by
    unfold tailD tailY tailX
    linarith only [hX, hY]
  have hD' : tailD p z ≤ 1.001 := by
    unfold tailD tailY tailX
    linarith only [hX', hY']
  exact ⟨hh, hh₂, ha, hL, hN, hD, hD', tail_demand ha hD hx.1.le hY htx hk⟩

end JointEntropy
