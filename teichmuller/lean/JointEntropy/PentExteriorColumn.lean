import JointEntropy.PentExteriorLow

noncomputable section
open Set MeasureTheory Real
open scoped Classical
namespace JointEntropy.Grid.PentExterior
open MinAxis PentProjection Cross
variable {m : ℕ} {p x t s L Z : ℝ}

open Quart Teichmuller
open PentProjection (inner)
variable {I D : Set ℝ}
variable {A B : Set (Fin m)}

def inBill (p x : ℝ) (B A : Set (Fin m)) := nlen x A * inside p false (nlen x B) (nlen x A)
def highFee (B A : Set (Fin m)) (t : ℝ) := ∑ i ∈ A.toFinset, gap B i * beamCell B i t

theorem empty_scaled (p t : ℝ) (_ht : 0 < t) : scaled p (∅ : Set (Fin m)) t = 0 := by
  simp [scaled,PentProjection.angle,stretch,dilation,strip,PentProjection.cost]
  right
  exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [min_eq_right hs.1.le,zero_mul]

theorem scaled_bound (hp : p ∈ Icc (2:ℝ) 9.411) (hx : 0 < x) (ht : 0 < t)
    (hb : nz B) (hs : A ⊆ B) :
    0.36 * scaled p A t ≤ x * inBill p x B A + 0.36 * (lowFee B t + highFee B A t) := by
  have hp₁ : 1 < p := by linarith only [hp.1]
  by_cases ha : A.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp ha,empty_scaled p t ht]
    simpa [inBill,nlen,frac,highFee] using (show 0 ≤ (0.36:ℝ)*lowFee B t from
      mul_nonneg (by norm_num) (low_nn B t))
  have ha₀ : 0 < frac A := by simpa [nlen] using nlen_pos zero_lt_one ha.choose_spec
  have hb₀ : 0 < frac B := hb
  have hh : stretch t A ⊆ stretch t B := by
    intro w hw
    obtain ⟨i,hi,hy⟩ := mem_stretch.mp hw
    exact mem_stretch.mpr ⟨_,hs hi,hy⟩
  have h := split_angle ⟨hp₁,hp.2⟩ (stretch_track ht ha₀) (stretch_track ht hb) hh
  rw [stretch_volume ht,stretch_volume ht,nlen,nlen,div_div_div_cancel_right₀ ht.ne'] at h
  have hbound : t * outer p (stretch t A) (stretch t B) ≤ lowFee B t + highFee B A t := by
    rcases le_total t (frac B) with hl|hl
    · refine (low_outer hp₁ ht hl A).trans (le_add_of_nonneg_right ?_)
      exact Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (rank_ge _ _)) (cell_mem hb i t).1
    rcases hl.eq_or_lt with he|he
    · exact (low_outer hp₁ ht he.ge A).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        mul_nonneg (sub_nonneg.mpr (rank_ge _ _)) (cell_mem hb i t).1))
    exact (high_grid hp he ha₀ hb hs).trans (le_add_of_nonneg_left (low_nn B t))
  have hpay : x * inBill p x B A = 0.36 * (t*((frac B/t-frac A/t)*ω p (frac A/frac B))) := by
    simp only [inBill,inside,nlen,Bool.false_eq_true,ite_false,div_div_div_cancel_right₀ hx.ne']
    field_simp
  rw [hpay,scaled]
  linarith only [mul_le_mul_of_nonneg_left h ht.le,hbound]

theorem cell_int (hb : nz B) (i : Fin m) {S : Set ℝ} (hm : MeasurableSet S) (hf : volume S ≠ ⊤) :
    IntegrableOn (beamCell B i) S := (cell_product hb i hm hf).integral_prod_right

theorem per_column (hp : p ∈ Icc (2:ℝ) 9.411) (hx : 0 < x) (hb : nz B)
    (hs : A ⊆ B) (y : Fin m) :
    0.36 * (∫ t in segment y, scaled p A t) ≤
      x * (1/(m:ℝ)) * inBill p x B A + 0.36 * ((∫ t in segment y, lowFee B t) +
        ∑ i ∈ A.toFinset, gap B i * ∫ t in segment y, beamCell B i t) := by
  have ha := (scaled_int (by linarith only [hp.1] : 1 < p) A).mono_set
    ((segment_sub y).trans Ioo_subset_Icc_self)
  have hl := (low_data hb).1.integrableOn (s := segment y)
  have hh (i : Fin m) (_ : i ∈ A.toFinset) : IntegrableOn (fun t => gap B i * beamCell B i t) (segment y) :=
    (cell_int hb i (segment_measurable _) measure_Ioo_lt_top.ne).const_mul _
  have hf : volume (segment y) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hc := integrableOn_const (C := x * inBill p x B A) hf
  have hab : IntegrableOn (fun t => lowFee B t + ∑ i ∈ A.toFinset, gap B i * beamCell B i t) (segment y) :=
    hl.add (integrable_finsetSum _ hh)
  have hm := setIntegral_mono_on (ha.const_mul (0.36:ℝ))
    (hc.add (hab.const_mul (0.36:ℝ))) (segment_measurable y)
    (fun t ht => scaled_bound hp hx (segment_sub y ht).1 hb hs)
  simp only [Pi.add_apply] at hm
  rw [integral_add hc (hab.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_add hl (integrable_finsetSum _ hh),integral_finsetSum _ hh,
    setIntegral_const,smul_eq_mul,segment_length] at hm
  simp_rw [integral_const_mul] at hm
  linarith only [hm]

end JointEntropy.Grid.PentExterior
