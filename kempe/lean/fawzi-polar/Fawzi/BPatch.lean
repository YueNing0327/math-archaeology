import Fawzi.BOpen
import Fawzi.BDimension
import Fawzi.BFrame
import Fawzi.BPencilBasis
import Fawzi.BSlice

/-! The actual integer pencil: an open Gram patch of its real polar frontier,
and a rank bound for every nonzero annihilating linear combination there. -/

namespace Fawzi.B
open Matrix Filter Topology
variable {m h : ℕ}

theorem pencil_patch_full (h0 : 0 < h) (hm : 2*h < m) :
    ∀ᶠ U in 𝓝 (outerFrame hm),
      0 < trace (constantMatrix ℝ m * (U * Uᵀ)) ∧
      polarPoint (constantMatrix ℝ m) (@directionMatrix ℝ _ m h) (U * Uᵀ) ∈
        frontier (polar (spectrahedron (constantMatrix ℝ m) (@directionMatrix ℝ _ m h))) ∧
      ∃ X : Matrix (Fin m) (Fin m) ℝ, m ≤ 2*h + X.rank ∧
      ∀ (t : ℝ) (y : PencilIndex m h → ℝ),
        (t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i) * U = (0 : Matrix (Fin m) (Fin (2*h)) ℝ) →
        t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i = t • X := by
  let : Nonempty (Fin (2 * h)) := ⟨⟨0, by omega⟩⟩
  let f := Fintype.equivOfCardEq (pencilIndex_card_exterior m h h0 (by omega))
  let e := fun i => (f i).val
  have he (Z : Matrix (Fin m) (Fin m) ℝ) : readEntries e Z = 0 ↔
      ∀ i j : Fin m, i ≤ j → ¬ (h ≤ i.val ∧ j.val + h < m) → Z i j = 0 := by
    constructor
    · intro hz i j hij hh
      obtain ⟨k, hk⟩ := f.surjective ⟨(i, j), hij, hh⟩
      have ht := congrFun hz k
      simpa only [readEntries, e, hk, Pi.zero_apply] using ht
    · intro hz
      exact funext fun i => hz _ _ (f i).property.1 (f i).property.2
  have he' (Z : Matrix (Fin m) (Fin m) ℝ) (hs : Z.IsSymm) :
      readEntries e Z = 0 ↔ Z * outerFrame hm = 0 :=
    (he Z).trans (outerFrame_zero_iff hm Z hs)
  have hlin (x : PencilIndex m h → ℝ)
      (hz : readEntries e (∑ i, x i • directionMatrix ℝ i) = 0) : x = 0 :=
    exteriorZero_injective h0 hm x ((he _).mp hz)
  obtain ⟨x, c, hc, hx⟩ := central_witness h0 hm
  have hz : affineMatrix (constantMatrix ℝ m) (directionMatrix ℝ) x * outerFrame hm = 0 := by
    rw [hx, Matrix.smul_mul, outerFrame_central_zero, smul_zero]
  have hp : (affineMatrix (constantMatrix ℝ m) (directionMatrix ℝ) x +
      outerFrame hm * (outerFrame hm)ᵀ).PosDef := by
    rw [hx]
    exact outerFrame_posDef hm c hc
  simpa only [Fintype.card_fin] using real_open_patch (constantMatrix_posDef m)
    (directionMatrix_isSymm ℝ) (outerFrame_orthonormal hm) he' hlin hz hp

theorem pencil_patch (h0 : 0 < h) (hm : 2*h < m) :
    ∀ᶠ U in 𝓝 (outerFrame hm),
      0 < trace (constantMatrix ℝ m * (U * Uᵀ)) ∧
      polarPoint (constantMatrix ℝ m) (@directionMatrix ℝ _ m h) (U * Uᵀ) ∈
        frontier (polar (spectrahedron (constantMatrix ℝ m) (@directionMatrix ℝ _ m h))) ∧
      ∀ (t : ℝ) (y : PencilIndex m h → ℝ),
        (t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i) * U = (0 : Matrix (Fin m) (Fin (2*h)) ℝ) →
        t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i ≠ 0 →
        m ≤ 2*h + (t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i).rank := by
  filter_upwards [pencil_patch_full h0 hm] with U hu
  obtain ⟨htr, hf, X, hX, he⟩ := hu
  refine ⟨htr, hf, ?_⟩
  intro t y ha hne
  have hy := he t y ha
  have ht : t ≠ 0 := by
    intro ht
    apply hne
    rw [hy, ht, zero_smul]
  rw [hy, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ht)]
  exact hX

theorem pencil_patch_unique (h0 : 0 < h) (hm : 2*h < m) :
    ∀ᶠ U in 𝓝 (outerFrame hm),
      ∃ X : Matrix (Fin m) (Fin m) ℝ, m ≤ 2*h + X.rank ∧
      ∀ (t : ℝ) (y : PencilIndex m h → ℝ),
        (t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i) * U = (0 : Matrix (Fin m) (Fin (2*h)) ℝ) →
        t • constantMatrix ℝ m + ∑ i, y i • directionMatrix ℝ i = t • X := by
  filter_upwards [pencil_patch_full h0 hm] with U hu
  exact hu.2.2

end Fawzi.B
