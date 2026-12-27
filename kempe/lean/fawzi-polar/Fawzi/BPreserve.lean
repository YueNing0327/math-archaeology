import Fawzi.BPencilHilbert
import Fawzi.BHilbertImage
import Fawzi.BHilbertLead

/-! # B: the linear projection preserves the Hilbert degree

The two Hilbert functions are not assumed equal. Only an eventual comparison
with a degree-independent shift is needed.
-/

open Matrix MvPolynomial Filter
noncomputable section
namespace Fawzi.B

variable {K : Type*} [Field K] {m h n : ℕ}

/-- Match the hypersurface relation with the numerical dimension of the
homogeneous piece of the actual image algebra. -/
theorem pencilHilbert_of_principal {F : MvPolynomial (Option (PencilIndex m h)) K}
    (hcard : Fintype.card (PencilIndex m h) = n)
    (hF : F ≠ 0) (hh : F.IsHomogeneous F.totalDegree)
    (hker : ∀ Q, aeval (pencilCoordinates K m h) Q = 0 ↔ F ∣ Q)
    {k : ℕ} (hk : F.totalDegree ≤ k) :
    pencilHilbert K m h k = hypersurfaceHilbert n F.totalDegree k :=
  imagePiece_finrank (by rw [Fintype.card_option, hcard]) hF hh hker hk

theorem pencil_degree_of_shift {F : MvPolynomial (Option (PencilIndex m h)) K}
    (hcard : Fintype.card (PencilIndex m h) = n) (hn : 0 < n)
    (hF : F ≠ 0) (hh : F.IsHomogeneous F.totalDegree)
    (hker : ∀ Q, aeval (pencilCoordinates K m h) Q = 0 ↔ F ∣ Q)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ n-1)
    (hval : ∀ k : ℕ, 0 < k → P.eval (k:ℝ) = (coneHilbert K m (2*h) k : ℝ))
    (hshift : ∃ b n₀ : ℕ, ∀ k ≥ n₀,
      pencilHilbert K m h k ≤ coneHilbert K m (2*h) k ∧
      coneHilbert K m (2*h) k ≤ pencilHilbert K m h (k+b)) :
    P.coeff (n-1) = (F.totalDegree : ℝ) / (n-1).factorial := by
  obtain ⟨b, n₀, hb⟩ := hshift
  apply hilbert_lead (b := b) hn hP
  filter_upwards [eventually_ge_atTop n₀, eventually_ge_atTop F.totalDegree,
    eventually_gt_atTop 0] with k hk hd hp
  rw [hval k hp, ← pencilHilbert_of_principal hcard hF hh hker hd,
    ← pencilHilbert_of_principal hcard hF hh hker (show F.totalDegree ≤ k+b by omega)]
  exact ⟨Nat.cast_le.mpr (hb k hk).1, Nat.cast_le.mpr (hb k hk).2⟩

theorem pencil_degree_preserved [CharZero K] [IsAlgClosed K]
    (h0 : 0 < h) (hm : 2*h < m)
    (hcard : Fintype.card (PencilIndex m h) = n) (hn : 0 < n)
    {F : MvPolynomial (Option (PencilIndex m h)) K}
    (hF : F ≠ 0) (hh : F.IsHomogeneous F.totalDegree)
    (hker : ∀ Q, aeval (pencilCoordinates K m h) Q = 0 ↔ F ∣ Q)
    {P : Polynomial ℝ} (hP : P.natDegree ≤ n-1)
    (hval : ∀ k : ℕ, 0 < k → P.eval (k:ℝ) = (coneHilbert K m (2*h) k : ℝ))
    (N : Matrix (Fin m) (Fin m) (MvPolynomial (Option (PencilIndex m h)) K)) {d : ℕ}
    (hN : ∀ i j, (N i j).IsHomogeneous d)
    (hann : ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → Y.rank ≤ 2*h →
      N.map (eval (projection K m h Y)) * Y = 0)
    (Y₀ : Matrix (Fin m) (Fin m) K) (hs : Y₀.IsSymm) (hr : Y₀.rank ≤ 2*h)
    (hrank : m ≤ 2*h + (N.map (eval (projection K m h Y₀))).rank) :
    P.coeff (n-1) = (F.totalDegree : ℝ) / (n-1).factorial :=
  pencil_degree_of_shift hcard hn hF hh hker hP hval
    (pencil_hilbert_shift h0 hm N hN hann Y₀ hs hr hrank)

end Fawzi.B
