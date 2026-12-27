import Fawzi.ACostBlocks
import Fawzi.AGridInteger

/-! Padding a pencil keeps *the entire spectrahedron* unchanged. In particular
the polar, its real frontier, and the set of all boundary equations are unchanged.
The degree estimates below are natural-number inequalities, without logarithms. -/

noncomputable section
open Matrix

namespace Fawzi

variable {ι κ : Type} [Fintype ι] [Fintype κ] {n m : ℕ}
    {S : Set (ι → ℝ)} {M : Matrix κ κ ℝ} {L : ι → Matrix κ κ ℝ}
    {test other : ℕ → Prop}

/-- Add k constant unit entries and no new variables. -/
def padConst (k : ℕ) (M : Matrix κ κ ℝ) : Matrix (κ ⊕ Fin k) (κ ⊕ Fin k) ℝ :=
  fromBlocks M 0 0 1

def padDirections (k : ℕ) (L : ι → Matrix κ κ ℝ) :
    ι → Matrix (κ ⊕ Fin k) (κ ⊕ Fin k) ℝ :=
  fun i => fromBlocks (L i) 0 0 0

omit [Fintype κ] in
theorem affineMatrix_pad (k : ℕ) (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ)
    (x : ι → ℝ) :
    affineMatrix (padConst k M) (padDirections k L) x = padConst k (affineMatrix M L x) := by
  ext i j
  cases i <;> cases j <;>
    simp [affineMatrix, padConst, padDirections, Matrix.sum_apply]

theorem spectrahedron_pad (k : ℕ) (M : Matrix κ κ ℝ) (L : ι → Matrix κ κ ℝ) :
    spectrahedron (padConst k M) (padDirections k L) = spectrahedron M L := by
  ext x
  simp only [spectrahedron, Set.mem_ofPred_eq, affineMatrix_pad]
  simp only [padConst, A.diagBlocks_psd_iff,
    PosSemidef.one, and_true]

theorem Verified.pad (h : Verified n S M L test) (hm : n ≤ m) :
    Verified m S (padConst (m - n) M) (padDirections (m - n) L) test := by
  obtain ⟨⟨hc, hs, hl, he⟩, hrest⟩ := h
  refine ⟨⟨?_, IsSymm.fromBlocks hs rfl ?_, fun i => IsSymm.fromBlocks (hl i) rfl rfl,
    he.trans (spectrahedron_pad _ M L).symm⟩, hrest⟩
  · rw [Fintype.card_sum, Fintype.card_fin, hc, Nat.add_sub_of_le hm]
  · exact Matrix.transpose_one

theorem Verified.weaken (h : Verified n S M L test) (himp : ∀ d, test d → other d) :
    Verified n S M L other := by
  obtain ⟨hr, hb, he, hd⟩ := h
  exact ⟨hr, hb, he, fun P hp => himp _ (hd P hp)⟩

namespace A

/-- Uniform size-m degree lower bound with denominator C in the exponent. -/
def uniformTarget (C m d : ℕ) : Prop := 2 ^ (m^2) ≤ d^C

def origScale (m : ℕ) : ℕ := (m - 2) / 12
def intScale (m : ℕ) : ℕ := (m + 2) / 12

theorem origScale_bounds (hm : 14 ≤ m) :
    1 ≤ origScale m ∧ 12 * origScale m + 2 ≤ m ∧ m ≤ 25 * origScale m := by
  unfold origScale
  omega

theorem intScale_bounds (hm : 10 ≤ m) :
    1 ≤ intScale m ∧ 12 * intScale m - 2 ≤ m ∧ m ≤ 21 * intScale m := by
  unfold intScale
  omega

theorem uniform_of_target {a b d : ℕ} (hm : m ≤ b * a) (h : target a d) :
    uniformTarget (b^2) m d := by
  calc
    2 ^ (m^2) ≤ (2 : ℕ) ^ ((b * a)^2) :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hm _)
    _ = ((2 : ℕ) ^ (a^2)) ^ (b^2) := by rw [mul_pow, Nat.mul_comm (b^2), pow_mul]
    _ ≤ d ^ (b^2) := Nat.pow_le_pow_left h _

theorem pad_original (hm : 14 ≤ m)
    (h : Verified (12 * origScale m + 2) S M L (target (origScale m))) :
    Verified m S (padConst (m - (12 * origScale m + 2)) M)
      (padDirections (m - (12 * origScale m + 2)) L) (uniformTarget 625 m) := by
  obtain ⟨_, hle, hupper⟩ := origScale_bounds hm
  exact (h.pad hle).weaken (fun _ => uniform_of_target hupper)

theorem pad_integer (hm : 10 ≤ m)
    (h : Verified (12 * intScale m - 2) S M L (target (intScale m))) :
    Verified m S (padConst (m - (12 * intScale m - 2)) M)
      (padDirections (m - (12 * intScale m - 2)) L) (uniformTarget 441 m) := by
  obtain ⟨_, hle, hupper⟩ := intScale_bounds hm
  exact (h.pad hle).weaken (fun _ => uniform_of_target hupper)

/-- Padding introduces only 0 and 1, so the original coefficient bound still holds. -/
theorem pad_pencilInt_integral (a k : ℕ) (i j : IntIdx a ⊕ Fin k) :
    ∃ z : ℤ, (z : ℝ) = padConst k (pencilInt (a := a) 0) i j ∧
      |z| ≤ ((6 * a - 1 : ℕ) : ℤ) + 2 := by
  rcases i with i | i <;> rcases j with j | j
  · exact pencilInt_integral a i j
  · exact ⟨0, by simp [padConst], by norm_num; omega⟩
  · exact ⟨0, by simp [padConst], by norm_num; omega⟩
  · by_cases h : i = j
    · exact ⟨1, by simp [padConst, h], by norm_num; omega⟩
    · exact ⟨0, by simp [padConst, h], by norm_num; omega⟩

theorem pad_directionsInt_integral (a k : ℕ) (v : IntCoord a) (i j : IntIdx a ⊕ Fin k) :
    ∃ z : ℤ, (z : ℝ) = padDirections k (directionsInt a) v i j ∧
      |z| ≤ ((6 * a - 1 : ℕ) : ℤ) + 2 := by
  rcases i with i | i <;> rcases j with j | j
  · exact directionsInt_integral a v i j
  all_goals exact ⟨0, by simp [padDirections], by norm_num; omega⟩

end A
end Fawzi


