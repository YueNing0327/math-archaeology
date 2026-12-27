import JointEntropy.HexWindowDefs

/-! Six-large §2: the logarithmic multiplier k may exceed L. A chord
from l to 1 transports its allowed gain and the pool bound together,
without dividing by 1-b. -/

namespace JointEntropy.Hex
open Set

variable {a a₀ D s L N k md mg e g l r b : ℝ}

private theorem width_chord (hl : l ∈ Ioo (0:ℝ) 1) (hb : b ∈ Icc l 1) :
    ((1-b)/(1-l))*Real.log l ≤ Real.log b := by
  have hd := sub_pos.mpr hl.2
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (mem_Ioi.mpr hl.1) (mem_Ioi.mpr (zero_lt_one : (0:ℝ) < 1))
    (div_nonneg (sub_nonneg.mpr hb.2) hd.le) (div_nonneg (sub_nonneg.mpr hb.1) hd.le)
    (by rw [← add_div, show 1-b+(b-l) = 1-l by ring, div_self hd.ne'])
  simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] at h
  rw [show (1-b)/(1-l)*l + (b-l)/(1-l) = b by field_simp; ring] at h
  exact h

private theorem multiplier_bound (hw : Window a a₀ D s L N k md mg e g l r)
    (hb : b ∈ Icc l 1) (hb0 : 0 < b) :
    -2*k*Real.log b ≤ -2*L*Real.log b + 2*mg*(1-b) := by
  have hmg : 0 ≤ mg := hw.modes.elim (fun h => h.2.1) (fun h => h.2.1)
  rcases le_or_gt k L with hk|hk
  · linarith only [mul_le_mul_of_nonpos_right hk (Real.log_nonpos hb0.le hb.2),
      mul_nonneg hmg (sub_nonneg.mpr hb.2)]
  obtain ⟨hl,hgain⟩ := hw.gain.resolve_left hk.not_ge
  rcases (hb.1.trans hb.2).eq_or_lt with hl'|hl'
  · rw [le_antisymm hb.2 (hl' ▸ hb.1), Real.log_one]
    ring_nf
    exact le_rfl
  have ht := div_nonneg (sub_nonneg.mpr hb.2) (sub_nonneg.mpr hl'.le)
  have he := mul_le_mul_of_nonneg_right hgain ht
  rw [mul_assoc mg, mul_div_cancel₀ _ (sub_pos.mpr hl').ne'] at he
  linarith only [he, mul_le_mul_of_nonneg_left (width_chord ⟨hl,hl'⟩ hb) (sub_nonneg.mpr hk.le)]

theorem Window.credit_bounds (hw : Window a a₀ D s L N k md mg e g l r)
    (hb : b ∈ Icc l r) (hb0 : 0 < b) :
    credit L N k b ∈ Icc 0 (-2*L*Real.log b + 2*mg*(1-b)) ∧
    e*(1-b)*(1+2*ρ) ≤ quota L N b - ρ*credit L N k b ∧
    (g = 0 ∨ credit L N k b = -2*k*Real.log b) := by
  have hr := rate_window.1
  have hb' : b ∈ Icc l 1 := ⟨hb.1,hb.2.trans hw.hr⟩
  have hb1 := sub_nonneg.mpr hb'.2
  have hP : 0 ≤ quota L N b := le_min (mul_nonneg hw.hL.le hb1) hw.hN.le
  have hJ : 0 ≤ -2*k*Real.log b :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith only [hw.hk]) (Real.log_nonpos hb0.le hb'.2)
  refine ⟨⟨le_min hJ (div_nonneg hP hr.le),
    (min_le_left _ _).trans (multiplier_bound hw hb' hb0)⟩, ?_⟩
  rcases hw.pool with ⟨he,hg⟩ | ⟨hl,hl1,hpool⟩
  · have h : credit L N k b * ρ ≤ quota L N b := (le_div_iff₀ hr).mp (min_le_right _ _)
    refine ⟨?_, Or.inl hg⟩
    rw [he,zero_mul,zero_mul,mul_comm ρ]
    exact sub_nonneg.mpr h
  have hd := sub_pos.mpr hl1
  have hmin : min L (N/(1-l)) * (1-b) ≤ quota L N b := by
    refine le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hb1) ?_
    calc
      _ ≤ N/(1-l) * (1-b) := mul_le_mul_of_nonneg_right (min_le_right _ _) hb1
      _ ≤ N/(1-l) * (1-l) := mul_le_mul_of_nonneg_left (sub_le_sub_left hb.1 1)
        (div_nonneg hw.hN.le hd.le)
      _ = N := div_mul_cancel₀ N hd.ne'
  have hk := hw.hk
  have hlog : 2*ρ*k*Real.log l/(1-l) * (1-b) ≤ 2*ρ*k*Real.log b := by
    rw [show 2*ρ*k*Real.log l/(1-l) * (1-b) =
      2*ρ*k * ((1-b)/(1-l) * Real.log l) by ring]
    exact mul_le_mul_of_nonneg_left (width_chord ⟨hl,hl1⟩ hb') (by positivity)
  have hdρ : 0 < 1+2*ρ := by positivity
  have hbudget : e*(1-b)*(1+2*ρ) ≤ quota L N b - ρ*(-2*k*Real.log b) := by
    linarith only [hmin, hlog, mul_le_mul_of_nonneg_right ((le_div_iff₀ hdρ).mp hpool) hb1]
  have heq : credit L N k b = -2*k*Real.log b := by
    refine min_eq_left ((le_div_iff₀ hr).mpr ?_)
    linarith only [hbudget, mul_nonneg (mul_nonneg hw.he.1 hb1) hdρ.le]
  exact ⟨by rw [heq]; exact hbudget, Or.inr heq⟩

end JointEntropy.Hex
