import Fawzi.APencilDefs

/-! # A: linearity, symmetric coefficient matrices and exact LMI orders. -/

noncomputable section
namespace Fawzi.A
open Matrix

variable {a : ℕ}

theorem card_gridIdx (a : ℕ) : Fintype.card (GridIdx a) = 6 * a - 1 := by
  simp only [GridIdx, LeftIdx, RightIdx, Fintype.card_sum, Fintype.card_fin]
  omega

theorem card_origIdx (ha : 0 < a) : Fintype.card (OrigIdx a) = 12 * a + 2 := by
  simp only [OrigIdx, IntIdx, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  omega

theorem card_intIdx (a : ℕ) : Fintype.card (IntIdx a) = 12 * a - 2 := by
  simp only [IntIdx, Fintype.card_sum, Fintype.card_fin]
  omega

theorem gridH_isSymm (y : HCoord a → ℝ) : (gridH y).IsSymm := by
  unfold gridH
  refine IsSymm.fromBlocks (IsSymm.ext fun i j => ?_) transpose_zero (IsSymm.ext fun i j => ?_)
  · exact congrArg (fun z => y (.inl z)) Sym2.eq_swap
  · exact congrArg (fun z => y (.inr z)) Sym2.eq_swap

theorem gridX_isSymm (b : Bool) (x : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) :
    (gridX b x Y).IsSymm :=
  IsSymm.fromBlocks isSymm_zero rfl isSymm_zero

theorem pencilOrigH_isSymm (c : ℝ) (x : OrigCoord a → ℝ) : (pencilOrigH c x).IsSymm := by
  unfold pencilOrigH gridLMI
  dsimp only
  have hY := (gridH_isSymm (x ∘ Sum.inr)).add (isSymm_one.smul (c * gridShift a))
  exact IsSymm.fromBlocks (IsSymm.fromBlocks ((isSymm_one.smul _).add hY)
    (gridX_isSymm ..).eq hY) transpose_zero (IsSymm.fromBlocks
      (IsSymm.fromBlocks (IsSymm.ext fun _ _ => rfl) rfl (IsSymm.ext fun _ _ => rfl))
      transpose_zero (IsSymm.fromBlocks (IsSymm.ext fun _ _ => rfl) transpose_zero
        (IsSymm.ext fun _ _ => rfl)))

theorem pencilIntH_isSymm (c : ℝ) (x : IntCoord a → ℝ) : (pencilIntH c x).IsSymm := by
  have hY := (isSymm_one.smul c).add (gridH_isSymm (x ∘ Sum.inr))
  exact IsSymm.fromBlocks ((isSymm_one.smul _).add (hY.smul (2 : ℝ)))
    ((gridX_isSymm ..).smul (√2 : ℝ)).eq hY

theorem gridH_zero : gridH (a := a) 0 = 0 := fromBlocks_zero

theorem gridH_add (x x' : HCoord a → ℝ) :
    gridH (x + x') = gridH x + gridH x' := by
  unfold gridH
  rw [fromBlocks_add, zero_add, zero_add]
  rfl

theorem gridH_smul (s : ℝ) (x : HCoord a → ℝ) :
    gridH (s • x) = s • gridH x := by
  unfold gridH
  rw [fromBlocks_smul, smul_zero, smul_zero]
  rfl

theorem gridX_add (b : Bool) (x x' : ℝ) (Y Y' : Matrix (GridIdx a) (GridIdx a) ℝ) :
    gridX b (x + x') (Y + Y') = gridX b x Y + gridX b x' Y' := by
  have h := gridU_add b x x' Y.toBlocks₁₁.toBlocks₁₁ Y.toBlocks₁₁.toBlocks₁₂
    Y.toBlocks₁₁.toBlocks₂₂ Y'.toBlocks₁₁.toBlocks₁₁ Y'.toBlocks₁₁.toBlocks₁₂
    Y'.toBlocks₁₁.toBlocks₂₂
  unfold gridX
  dsimp only
  rw [fromBlocks_add, zero_add, zero_add, ← transpose_add, ← h]
  rfl

theorem gridX_smul (b : Bool) (s x : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) :
    gridX b (s * x) (s • Y) = s • gridX b x Y := by
  have h := gridU_smul b s x Y.toBlocks₁₁.toBlocks₁₁ Y.toBlocks₁₁.toBlocks₁₂
    Y.toBlocks₁₁.toBlocks₂₂
  unfold gridX
  dsimp only
  rw [fromBlocks_smul, smul_zero, smul_zero, ← transpose_smul, ← h]
  rfl

theorem gridX_zero (b : Bool) : gridX (a := a) b 0 0 = 0 := by
  simpa using gridX_smul (a := a) b 0 0 0

def gridH_linear (a : ℕ) : (HCoord a → ℝ) →ₗ[ℝ] Matrix (GridIdx a) (GridIdx a) ℝ where
  toFun := gridH
  map_add' := gridH_add
  map_smul' := gridH_smul

def gridX_linear (a : ℕ) (b : Bool) : (ℝ × Matrix (GridIdx a) (GridIdx a) ℝ) →ₗ[ℝ]
    Matrix (GridIdx a) (GridIdx a) ℝ where
  toFun p := gridX b p.1 p.2
  map_add' p q := gridX_add b p.1 q.1 p.2 q.2
  map_smul' s p := gridX_smul b s p.1 p.2

def gridLast_linear (a : ℕ) : Matrix (Fin a) (Fin a) ℝ →ₗ[ℝ] ℝ where
  toFun := gridLast
  map_add' Y Y' := by
    unfold gridLast
    cases a * a with
    | zero => simp [gridEntry]
    | succ k =>
      simp only [gridEntry]
      split <;> first | rfl | simp
  map_smul' s Y := by
    unfold gridLast
    cases a * a with
    | zero => simp [gridEntry]
    | succ k =>
      simp only [gridEntry]
      split <;> first | rfl | simp

theorem gridH_exists {Y : Matrix (GridIdx a) (GridIdx a) ℝ} (hs : Y.IsSymm)
    (h12 : Y.toBlocks₁₂ = 0) (h21 : Y.toBlocks₂₁ = 0) : ∃ x, gridH x = Y := by
  let u : Sym2 (LeftIdx a) → ℝ := Sym2.lift
    ⟨fun i j => Y (.inl i) (.inl j), fun i j => hs.apply (.inl j) (.inl i)⟩
  let v : Sym2 (RightIdx a) → ℝ := Sym2.lift
    ⟨fun i j => Y (.inr i) (.inr j), fun i j => hs.apply (.inr j) (.inr i)⟩
  refine ⟨Sum.elim u v, ?_⟩
  change fromBlocks Y.toBlocks₁₁ 0 0 Y.toBlocks₂₂ = Y
  rw [← h12, ← h21, fromBlocks_toBlocks]


private theorem last_add (Y Y' : Matrix (GridIdx a) (GridIdx a) ℝ) :
    gridLast (Y + Y').toBlocks₁₁.toBlocks₁₂ =
      gridLast Y.toBlocks₁₁.toBlocks₁₂ + gridLast Y'.toBlocks₁₁.toBlocks₁₂ :=
  map_add (gridLast_linear a) Y.toBlocks₁₁.toBlocks₁₂ Y'.toBlocks₁₁.toBlocks₁₂

private theorem last_smul (s : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) :
    gridLast (s • Y).toBlocks₁₁.toBlocks₁₂ = s * gridLast Y.toBlocks₁₁.toBlocks₁₂ :=
  map_smul (gridLast_linear a) s Y.toBlocks₁₁.toBlocks₁₂

private theorem oneBlock_add (u v : ℝ) : oneBlock (u + v) = oneBlock u + oneBlock v := rfl
private theorem oneBlock_smul (s u : ℝ) : oneBlock (s * u) = s • oneBlock u := rfl

theorem gridLMI_add (l x u : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) (w l' x' u' : ℝ)
    (Y' : Matrix (GridIdx a) (GridIdx a) ℝ) (w' : ℝ) :
    gridLMI (l + l') (x + x') (u + u') (Y + Y') (w + w') =
      gridLMI l x u Y w + gridLMI l' x' u' Y' w' := by
  simp only [gridLMI, gridX_add, last_add, trace_add, add_div, fromBlocks_add, zero_add,
    add_sub_add_comm, oneBlock_add, add_smul]
  rw [add_add_add_comm (l • (1 : Matrix (GridIdx a) (GridIdx a) ℝ)) (l' • 1) Y Y']

theorem gridLMI_smul (s l x u : ℝ) (Y : Matrix (GridIdx a) (GridIdx a) ℝ) (w : ℝ) :
    gridLMI (s * l) (s * x) (s * u) (s • Y) (s * w) = s • gridLMI l x u Y w := by
  simp only [gridLMI, gridX_smul, last_smul, trace_smul, smul_eq_mul, fromBlocks_smul,
    smul_zero, smul_add, mul_div_assoc, ← mul_sub, oneBlock_smul, mul_smul]

theorem pencilOrigH_add (c c' : ℝ) (x x' : OrigCoord a → ℝ) :
    pencilOrigH (c + c') (x + x') = pencilOrigH c x + pencilOrigH c' x' := by
  have hc : (x + x') ∘ Sum.inr = (x ∘ Sum.inr) + (x' ∘ Sum.inr) := rfl
  simp only [pencilOrigH, Pi.add_apply, hc, gridH_add, ← gridLMI_add]
  congr 1
  · ring
  · ring
  · ring
  · rw [add_mul, add_smul, add_add_add_comm]
  · ring

theorem pencilOrigH_smul (s c : ℝ) (x : OrigCoord a → ℝ) :
    pencilOrigH (s * c) (s • x) = s • pencilOrigH c x := by
  have hc : (s • x) ∘ Sum.inr = s • (x ∘ Sum.inr) := rfl
  simp only [pencilOrigH, Pi.smul_apply, smul_eq_mul, hc, gridH_smul, ← gridLMI_smul]
  congr 1
  · ring
  · ring
  · ring
  · rw [smul_add, mul_assoc, mul_smul]
  · ring

theorem pencilIntH_add (c c' : ℝ) (x x' : IntCoord a → ℝ) :
    pencilIntH (c + c') (x + x') = pencilIntH c x + pencilIntH c' x' := by
  have hc : (x + x') ∘ Sum.inr = (x ∘ Sum.inr) + (x' ∘ Sum.inr) := rfl
  have hY : (c + c') • 1 + gridH ((x + x') ∘ Sum.inr) =
      (c • 1 + gridH (x ∘ Sum.inr)) + (c' • 1 + gridH (x' ∘ Sum.inr)) := by
    rw [hc, gridH_add, add_smul, add_add_add_comm]
  unfold pencilIntH
  dsimp only
  rw [hY, hc, gridH_add, Pi.add_apply, gridX_add, trace_add, mul_add, add_sub_add_comm,
    add_smul, smul_add, smul_add (√2 : ℝ), fromBlocks_add, add_add_add_comm]

theorem pencilIntH_smul (s c : ℝ) (x : IntCoord a → ℝ) :
    pencilIntH (s * c) (s • x) = s • pencilIntH c x := by
  have hc : (s • x) ∘ Sum.inr = s • (x ∘ Sum.inr) := rfl
  have hY : (s * c) • 1 + gridH ((s • x) ∘ Sum.inr) =
      s • (c • 1 + gridH (x ∘ Sum.inr)) := by
    rw [hc, gridH_smul, smul_add, mul_smul]
  unfold pencilIntH
  dsimp only
  rw [hY, hc, gridH_smul, Pi.smul_apply, smul_eq_mul, gridX_smul, trace_smul,
    smul_eq_mul, mul_left_comm (gridN a) s c, ← mul_sub, mul_smul, fromBlocks_smul,
    smul_add s _ ((2 : ℝ) • _), smul_comm s (2 : ℝ), smul_comm s (√2 : ℝ)]

private theorem sum_single_linear {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →ₗ[ℝ] Matrix κ κ ℝ) (x : ι → ℝ) :
    f x = ∑ i, x i • f (Pi.single i 1) := by
  have hx : (∑ i, x i • (Pi.single i 1 : ι → ℝ)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa only [map_sum, map_smul] using congrArg f hx.symm

theorem pencilOrigH_zero (x : OrigCoord a → ℝ) :
    pencilOrigH 0 x = ∑ i, x i • directionsOrig a i := by
  let f : (OrigCoord a → ℝ) →ₗ[ℝ] Matrix (OrigIdx a) (OrigIdx a) ℝ :=
    { toFun := pencilOrigH 0
      map_add' := fun y z => by simpa using pencilOrigH_add 0 0 y z
      map_smul' := fun s y => by simpa using pencilOrigH_smul s 0 y }
  exact sum_single_linear f x

theorem pencilIntH_zero (x : IntCoord a → ℝ) :
    pencilIntH 0 x = ∑ i, x i • directionsInt a i := by
  let f : (IntCoord a → ℝ) →ₗ[ℝ] Matrix (IntIdx a) (IntIdx a) ℝ :=
    { toFun := pencilIntH 0
      map_add' := fun y z => by simpa using pencilIntH_add 0 0 y z
      map_smul' := fun s y => by simpa using pencilIntH_smul s 0 y }
  exact sum_single_linear f x

theorem pencilOrig_eq (x : OrigCoord a → ℝ) :
    pencilOrig x = affineMatrix (pencilOrig 0) (directionsOrig a) x := by
  unfold affineMatrix pencilOrig
  rw [← pencilOrigH_zero, ← pencilOrigH_add, add_zero, zero_add]

theorem pencilInt_eq (x : IntCoord a → ℝ) :
    pencilInt x = affineMatrix (pencilInt 0) (directionsInt a) x := by
  unfold affineMatrix pencilInt
  rw [← pencilIntH_zero, ← pencilIntH_add, add_zero, zero_add]

theorem setOrig_eq (a : ℕ) : setOrig a = spectrahedron (pencilOrig 0) (directionsOrig a) := by
  ext x
  change (pencilOrig x).PosSemidef ↔ _
  rw [pencilOrig_eq]
  rfl

theorem setInt_eq (a : ℕ) : setInt a = spectrahedron (pencilInt 0) (directionsInt a) := by
  ext x
  change (pencilInt x).PosSemidef ↔ _
  rw [pencilInt_eq]
  rfl

theorem realizationOrig (ha : 0 < a) :
    Realization (12 * a + 2) (setOrig a) (pencilOrig 0) (directionsOrig a) :=
  ⟨card_origIdx ha, pencilOrigH_isSymm 1 0,
    fun i => pencilOrigH_isSymm 0 (Pi.single i 1), setOrig_eq a⟩

theorem realizationInt (a : ℕ) :
    Realization (12 * a - 2) (setInt a) (pencilInt 0) (directionsInt a) :=
  ⟨card_intIdx a, pencilIntH_isSymm 1 0,
    fun i => pencilIntH_isSymm 0 (Pi.single i 1), setInt_eq a⟩

end Fawzi.A
