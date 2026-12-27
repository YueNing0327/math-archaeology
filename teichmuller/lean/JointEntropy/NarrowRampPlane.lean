import JointEntropy.NarrowRampDefs
import JointEntropy.LowSlope
import JointEntropy.NarrowRampBand
import JointEntropy.NarrowRampStarts

/-! Plane variation without an almost-everywhere choice of the active
prefix or of a slope at a kink. Use an upper tangent on each band. -/
noncomputable section
open Set Filter
open scoped Topology Classical
namespace JointEntropy.Grid.Narrow.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand Claim speed planeRate sliced drate
  new_price slope_price price_jet band_sum band_jet starts_sum plane_jet net_jet
  penalty penalty_bounds penalty_nonneg penalty_mono
variable {d m : ℕ} {p t : ℝ} {P : Low.Tariff} {f : Fin m → ℝ} {i : Fin m}

theorem plane_jet (hr : Low.Reserve P) (hf : ∀ j, 0 ≤ f j) (hi : t ∈ segment i)
    (hne : t ∉ marks f) : Jet (plane P f) t (planeRate P f i t) := by
  have ht := (segment_sub i hi).1
  have hx (h : ℝ) (hh : h ∈ marks f) :
      Jet (fun s => thick f h s * band P f h s) t (speed P f i h t) := by
    rcases ((floor_le hf hh).1.trans (floor_le hf hh).2).eq_or_lt with h0 | h0
    · subst h
      simp only [speed, starts, thick_zero hf, show t ∉ Ioc (floorAt f 0) 0 from
        fun ht' => ht.not_ge ht'.2, ite_false, zero_mul, zero_add]
      exact jet_of_deriv (hasDerivAt_const t 0)
    · refine (band_jet hr hi h0 hne).mul_left (thick_deriv hf hh ht hne) ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (thick_bounds hf hh (ht.le.trans hs)).1
  refine (jet_sum _ hx).mono ?_
  simp only [speed, planeRate, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    starts_sum hr hf ht hne, lowering_sum hf ht]
  linarith only [entry_sum hf ht i]

theorem net_jet {c : Pt d} (hp : 1 < p) (hc : 0 ≤ c) (k : Fin d)
    (hr : Low.Reserve P) (hf : ∀ j, 0 ≤ f j) (hi : t ∈ segment i) (hne : t ∉ marks f) :
    Jet (net p P c k f) t ((if 0 < f i then 2*qMean p c k*t else 0) -
      qHat p c k * invoiceLine P (high f t) t) := by
  obtain ⟨h₁,h₂⟩ := qHat_bounds hp hc k
  have hd := jet_of_deriv ((len_deriv hi (deck f)).pow 2)
  refine ((hd.const_mul (sub_nonneg.mpr h₂)).add ((plane_jet hr hf hi hne).const_mul h₁)).mono ?_
  have hL := (len_bounds (deck f) (segment_sub i hi).1.le).2
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, planeRate,
    show i ∈ deck f ↔ 0 < f i from Iff.rfl]
  split_ifs
  · linarith only [mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr hL)]
  · exact le_of_eq (by ring)
end JointEntropy.Grid.Narrow.Ramp
