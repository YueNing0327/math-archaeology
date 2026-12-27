import JointEntropy.ThreeDefs

/-! Counts on the two-dimensional frame and its one-dimensional base.
No nonemptiness or interval condition on either factor is needed. -/
open Set
namespace JointEntropy.Grid.Three

variable {m : ℕ}

theorem frame_vol [NeZero m] (D : Window m) :
    seats (frame D) = (m:ℝ)*rectVol D := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [seats_card, frame, Set.ncard_def, Set.encard_pi_eq_prod_encard,
    Fin.prod_univ_two, ENat.toNat_mul, Nat.cast_mul, rectVol, frac, frac,
    Set.ncard_def, Set.ncard_def]
  field_simp

theorem base_vol [NeZero m] (D : Window m) (i : Fin 2) :
    seats (base D i) = (m:ℝ)*frac (D (opposite i)) := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hb : base D i = univ.pi (fun _ : Fin 1 => D (opposite i)) := by
    ext x
    exact ⟨fun hx j _ => (Fin.eq_zero j).symm ▸ hx, fun hx => hx 0 (mem_univ _)⟩
  rw [seats_card, hb, Set.ncard_def, Set.encard_pi_eq_prod_encard,
    Fin.prod_univ_one, frac, mul_div_cancel₀ _ hm, Set.ncard_def]

theorem base_mass [NeZero m] (D : Window m) (i : Fin 2) :
    projMass (base D i) 0 = (m:ℝ)*frac (D (opposite i))^2 := by
  have hl (x : Cell 1 m) : line (base D i) 0 x = D (opposite i) := by
    ext j
    simp [line, base]
  simp only [projMass, hl, Finset.sum_const, Finset.card_univ, Cell, Fintype.card_fun,
    Fintype.card_fin, pow_one, nsmul_eq_mul]

theorem vol_mul [NeZero m] (D : Window m) (i : Fin 2) :
    frac (D i) * seats (base D i) = rectVol D := by
  rw [base_vol, rectVol]
  fin_cases i
  · change frac (D 0) * ((m:ℝ)*frac (D 1)) = _
    ring
  · change frac (D 1) * ((m:ℝ)*frac (D 0)) = _
    ring

end JointEntropy.Grid.Three
