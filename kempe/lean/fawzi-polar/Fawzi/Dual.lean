import Fawzi.DualPSD
import Fawzi.Support
import Mathlib.Analysis.LocallyConvex.Separation

/-! SDP duality for actual polar points, proved using finite-dimensional separation.
The dual parameter is cut by an inequality, so that the dual image contains zero.
Only contact forces equality in this cut. -/

open Matrix

noncomputable section

namespace Fawzi

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}

def dualMap (L : ι → Matrix κ κ ℝ) (Y : Matrix κ κ ℝ) : ι → ℝ :=
  fun i => -(L i * Y).trace

theorem trace_affine_mul (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) (x : ι → ℝ)
    (Y : Matrix κ κ ℝ) :
    (affineMatrix M L x * Y).trace = (M * Y).trace - dotProduct (dualMap L Y) x := by
  rw [dotProduct_comm]
  simp only [affineMatrix, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul, trace_add, trace_sum,
    trace_smul, smul_eq_mul, dotProduct, dualMap, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]

omit [Fintype ι] in
theorem continuous_dualMap (L : ι → Matrix κ κ ℝ) : Continuous (dualMap L) := by
  exact continuous_pi fun _ => (continuous_const.mul continuous_id).matrix_trace.neg

theorem convex_dualCut (M : Matrix κ κ ℝ) : Convex ℝ (dualCut M) := by
  intro Y hY Z hZ a b ha hb hab
  refine ⟨(hY.1.smul ha).add (hZ.1.smul hb), ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul]
  exact (add_le_add (mul_le_of_le_one_right ha hY.2)
    (mul_le_of_le_one_right hb hZ.2)).trans hab.le

omit [Fintype ι] in
theorem convex_dualImage (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) :
    Convex ℝ (dualMap L '' dualCut M) := by
  rintro _ ⟨Y, hY, rfl⟩ _ ⟨Z, hZ, rfl⟩ a b ha hb hab
  refine ⟨_, convex_dualCut M hY hZ ha hb hab, ?_⟩
  ext i
  simp only [dualMap, Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul,
    Pi.add_apply, Pi.smul_apply, mul_neg, neg_add]

theorem bipolar_subset {C : Set (ι → ℝ)} (hcv : Convex ℝ C) (hcl : IsClosed C)
    (h0 : 0 ∈ C) : polar (polar C) ⊆ C := by
  classical
  intro c hc
  by_contra hn
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hcv hcl hn
  have hpos : 0 < u := by simpa using hf 0 h0
  let x : ι → ℝ := fun i => f (Pi.single i 1)
  have hcomp (y : ι → ℝ) : dotProduct y x = f y := by
    calc
      dotProduct y x = ∑ i, f (Pi.single i (y i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hh : Pi.single i (y i) = y i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [hh, map_smul]
        rfl
      _ = f y := by rw [← map_sum, Finset.univ_sum_single]
  have hx : u⁻¹ • x ∈ polar C := by
    intro y hy
    rw [dotProduct_comm, dotProduct_smul, smul_eq_mul, hcomp, inv_mul_le_iff₀ hpos, mul_one]
    exact (hf y hy).le
  have h := hc _ hx
  rw [dotProduct_smul, smul_eq_mul, hcomp, inv_mul_le_iff₀ hpos, mul_one] at h
  exact hu.not_ge h

omit [Fintype κ] in
theorem hermitian_affine (hM : M.IsHermitian) (hL : ∀ i, (L i).IsSymm) (x : ι → ℝ) :
    (affineMatrix M L x).IsHermitian := by
  apply hM.add
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sum]
  exact Finset.sum_congr rfl fun i _ => ((hL i).smul (x i)).eq

theorem polar_dualImage (hM : M.PosDef) (hL : ∀ i, (L i).IsSymm) :
    polar (dualMap L '' dualCut M) = spectrahedron M L := by
  ext x
  constructor
  · intro hx
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hermitian_affine hM.isHermitian hL x) ?_
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hpd : 0 < (M * vecMulVec v v).trace := by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      simpa using hM.dotProduct_mulVec_pos hv
    let a := (M * vecMulVec v v).trace
    have hpos : 0 < a⁻¹ := inv_pos.mpr hpd
    have hrank : (vecMulVec v v).PosSemidef := by simpa using posSemidef_vecMulVec_self_star v
    have htrace : (M * (a⁻¹ • vecMulVec v v)).trace = 1 := by
      rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
      exact inv_mul_cancel₀ hpd.ne'
    have hbound := hx _ ⟨a⁻¹ • vecMulVec v v, ⟨hrank.smul hpos.le, htrace.le⟩, rfl⟩
    rw [dotProduct_comm, ← htrace, ← sub_nonneg, ← trace_affine_mul,
      Matrix.mul_smul, trace_smul, smul_eq_mul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      at hbound
    simpa using nonneg_of_mul_nonneg_right hbound hpos
  · rintro hx _ ⟨Y, hY, rfl⟩
    have h := trace_psd_mul_nonneg (M := affineMatrix M L x) hx hY.1
    rw [trace_affine_mul, sub_nonneg] at h
    rw [dotProduct_comm]
    exact h.trans hY.2

theorem polar_spectrahedron (hM : M.PosDef) (hL : ∀ i, (L i).IsSymm) :
    polar (spectrahedron M L) = dualMap L '' dualCut M := by
  rw [← polar_dualImage hM hL]
  refine Set.Subset.antisymm (bipolar_subset (convex_dualImage M L)
    ((isCompact_dualCut hM).image (continuous_dualMap L)).isClosed ?_) ?_
  · exact ⟨0, ⟨PosSemidef.zero, by simp⟩, by ext; simp [dualMap]⟩
  · intro c hc x hx
    rw [dotProduct_comm]
    exact hx _ hc

theorem dual_certificate (hM : M.PosDef) (hL : ∀ i, (L i).IsSymm)
    (hB : Body (spectrahedron M L)) {c : ι → ℝ}
    (hc : c ∈ frontier (polar (spectrahedron M L))) :
    ∃ (x : ι → ℝ) (Z : Matrix κ κ ℝ), dotProduct c x = 1 ∧ affineMatrix M L x * Z = 0 ∧
      ∀ i, c i = -Matrix.trace (Zᵀ * L i * Z) := by
  have hne : (spectrahedron M L).Nonempty := ⟨0, interior_subset hB.2⟩
  have hsupport := (mem_frontier_polar_iff hB.1 hne).mp hc
  have hp := (mem_polar_iff hB.1 hne).mpr hsupport.le
  obtain ⟨x, hx, he⟩ := support_attained hB.1 hne c
  have heq := he.trans hsupport
  rw [polar_spectrahedron hM hL] at hp
  obtain ⟨Y, hY, rfl⟩ := hp
  obtain ⟨Z, rfl⟩ := psd_factor hY.1
  refine ⟨x, Z, heq, complement_of_trace_zero hx ?_, ?_⟩
  · refine le_antisymm ?_ (trace_psd_mul_nonneg hx hY.1)
    rw [trace_affine_mul, heq, sub_nonpos]
    exact hY.2
  · intro i
    rw [dualMap, trace_mul_cycle', ← Matrix.mul_assoc]

end Fawzi
