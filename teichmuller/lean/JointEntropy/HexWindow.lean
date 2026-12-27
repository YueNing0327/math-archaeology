import JointEntropy.HexWindowBase
import JointEntropy.HexWindowPaid
import JointEntropy.HexWindowCredit
import JointEntropy.HexWindowPeak

/-! Six-large §4.1: transport one real window certificate to all
positive bad-width proportions in its closed interval. The kernel
weights and the row bill use the same quota and logarithmic credit. -/
open Set
namespace JointEntropy.Hex

variable {a a₀ D s L N k md mg e g l r b p z : ℝ}

private theorem demand_one {A q : ℝ} (ha : 0 < A) (hq : q ∈ Icc (0:ℝ) 1) :
    demand 1 A q ≤ demand 2.0472 A q := by
  have hpos := add_pos_of_pos_of_nonneg ha hq.1
  have hlog : 0 ≤ Real.log ((1+A)/(A+q)) := Real.log_nonneg ((one_le_div hpos).mpr (by linarith only [hq.2]))
  unfold demand
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (by positivity)) hlog

private theorem Window.check_row {h D' s' : ℝ}
    (hw : Window a a₀ D s L N k md mg e g l r)
    (hb : b ∈ Icc l r) (hb0 : 0 < b)
    (hc : g = 0 ∨ credit L N k b = -2*k*Real.log b)
    (hh : 0 ≤ h) (ha : a ≤ 1-h) (ha₀ : a₀ ≤ 1-2.0472*h)
    (hD : D ≤ D') (hD1 : D' ≤ 1) (hs : s ≤ s') :
    RowCheck b h D' s' (credit L N k b) e g md mg := by
  have hb1 := hb.2.trans hw.hr
  have hq₀ : 0 ≤ D*b+(1-b)*g :=
    add_nonneg (mul_nonneg hw.hD.le hb0.le) (mul_nonneg (sub_nonneg.mpr hb1) hw.hg.1)
  have hq := add_le_add_left (mul_le_mul_of_nonneg_right hD hb0.le) ((1-b)*g)
  have htest {F t : ℝ} (hbr : Branch F a D t L N k g l r) (hF : 1 ≤ F) :
      demand F (1-h) (D'*b+(1-b)*g) ≤ t+credit L N k b := by
    exact (demand_mono_q hF (hw.ha.trans_le ha) hq₀ hq).trans
      ((demand_mono_a hF hw.ha ha hq₀).trans
        (branch_bound hbr hF hw.ha hw.hD.le hw.hg.1 hw.hk hw.hl hb hb0 hw.hr hc))
  have hfull := (htest hw.full (by norm_num)).trans (add_le_add_left hs _)
  refine ⟨⟨hb0,hb1⟩, hh, hw.h₀.trans_le ha₀, ⟨hw.hD.le.trans hD,hD1⟩, hw.modes,
    ⟨hw.he.1,hw.he.2.trans (mul_le_mul_of_nonneg_left ha (by norm_num))⟩, hw.hg,
    hw.paid_mono hb hb0 ha, hw.zero_mono hb ha₀ hD, hfull, ?_⟩
  rcases hw.half with hmd | hhalf
  · rw [hmd, mul_zero, zero_add]
    have hq1 : D'*b+(1-b)*g ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hD1 hb0.le,
        mul_le_mul_of_nonneg_left hw.hg.2 (sub_nonneg.mpr hb1),hb1]
    exact (demand_one (hw.ha.trans_le ha) ⟨hq₀.trans hq,hq1⟩).trans hfull
  · linarith only [htest hhalf le_rfl,hs]

/-- The endpoint and peak checks are sufficient; all coefficients are
backed by the selected physical scale, including the zero-cutoff case. -/
theorem Window.sound (hw : Window a a₀ D s L N k md mg e g l r)
    (hw' : Backing p z l a a₀ D s L N md) (hp : 1 < p) (hz : 0 < z)
    (hb : b ∈ Icc l r) (hb0 : 0 < b) : Large p z b := by
  obtain ⟨η, old, Q, C, d, hη, hT, hQ, hD, hD1, hs, hN⟩ := hw'.price
  obtain ⟨m, hm, hwm, hwd⟩ :=
    hw.weights hb (weight_nonneg old hp hz hη) hw'.hL hN
  obtain ⟨hJ, hfee, hc⟩ := hw.credit_bounds hb hb0
  refine ⟨η, old, Q, C, d, m, quota L N b, credit L N k b, e, g, md, mg, hη, hT, hQ,
    hm, ?_, hw.check_row hb hb0 hc hw'.hh hw'.ha hw'.h₀ hD hD1 hs⟩
  have hb1 := hb.2.trans hw.hr
  have hu := sub_nonneg.mpr hb1
  have hP : quota L N b ∈ Icc 0 (room p z*(1-b)) :=
    ⟨le_min (mul_nonneg hw.hL.le hu) hw.hN.le,
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hw'.hL hu)⟩
  refine ⟨⟨hb0,hb1⟩, hw.hL.le.trans hw'.hL, hP, hwm, hwd, ⟨hJ.1, hJ.2.trans ?_⟩,
    hw.he.1, hfee⟩
  linarith only [mul_le_mul_of_nonpos_right hw'.hL (Real.log_nonpos hb0.le hb1)]

end JointEntropy.Hex
