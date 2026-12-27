import JointEntropy.QuartPairCost

/-! four.md §3, in counting units m^(-d). For each full cell use
the two projected lengths X and Y of its coordinate plane. Both
orientations use that same plane; their combined slack is (X-Y)^2. -/
open MeasureTheory Set Function
namespace JointEntropy.Grid.Quart

variable {d m : ℕ} {p : ℝ}

private theorem sum_remove (i : Fin (d+1)) (f : Cell d m → ℝ) :
    (∑ x : Cell (d+1) m, f (i.removeNth x)) = (m:ℝ)*∑ x, f x := by
  let e : Fin m × Cell d m ≃ Cell (d+1) m := Fin.insertNthEquiv (fun _ => Fin m) i
  rw [← e.sum_comp (fun x => f (i.removeNth x)), Fintype.sum_prod_type]
  simp only [e, Fin.insertNthEquiv_apply, Fin.removeNth_insertNth, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [NeZero m]

/-- A row is supported inside the opposite projection. This is a
statement about the actual occupied cells, not a compressed diagram. -/
theorem row_le_opposite (A : Set (Cell (d+1) m)) {i r : Fin (d+1)} {j l : Fin d}
    (hj : i.succAbove j = r) (hl : r.succAbove l = i)
    (x : Cell (d+1) m) (a : Fin m) :
    rowLength (tracks A i) (update (i.removeNth x) j a) ≤
      frac (line (foot A r) l (r.removeNth x)) := by
  have hsub : slices A i (update (i.removeNth x) j a) ⊆ line (foot A r) l (r.removeNth x) := by
    intro t ht
    have he : r.insertNth a (update (r.removeNth x) l t) =
        i.insertNth t (update (i.removeNth x) j a) := by
      have hne : i ≠ r := hj ▸ i.ne_succAbove j
      rw [Fin.insertNth_update, Fin.insertNth_update, Fin.insertNth_removeNth,
        Fin.insertNth_removeNth, hj, hl, update_comm hne]
    have hne : (slices A r (update (r.removeNth x) l t)).Nonempty :=
      ⟨a, show r.insertNth a (update (r.removeNth x) l t) ∈ A by rw [he]; exact ht⟩
    change 0 < volume.real (strip (slices A r (update (r.removeNth x) l t)))
    rw [strip_volume, frac]
    exact div_pos (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne))
      (Nat.cast_pos.mpr (NeZero.pos m))
  rw [rowLength, tracks, strip_volume, frac, frac]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard hsub)) (Nat.cast_nonneg _)

private theorem one_side (hp : 1 < p) (A : Set (Cell (d+1) m))
    {i r : Fin (d+1)} {j l : Fin d} (hj : i.succAbove j = r) (hl : r.succAbove l = i)
    (x : Cell (d+1) m) :
    gridT2 p (foot A i) (rowLength (tracks A i)) j (i.removeNth x) +
      Adaptive.depth (foot A i) (rowLength (tracks A i)) j (i.removeNth x) ≤
      frac (line (foot A i) j (i.removeNth x)) * frac (line (foot A r) l (r.removeNth x)) :=
  line_rectangle hp _ _ _ _ (frac_mem _).1 (row_le_opposite A hj hl x)

private theorem avg_side (p : ℝ) (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :
    (∑ x : Cell (d+1) m,
      (gridT2 p (foot A i) (rowLength (tracks A i)) j (i.removeNth x) +
        Adaptive.depth (foot A i) (rowLength (tracks A i)) j (i.removeNth x))) =
      (m:ℝ)*(widthCharge p (foot A i) (rowLength (tracks A i)) j + V A) := by
  rw [Finset.sum_add_distrib, sum_remove i (gridT2 _ _ _ j),
    sum_remove i (Adaptive.depth _ _ j), Adaptive.sum_depth (foot A i) (rowLength (tracks A i))
      (fun _ => measureReal_nonneg),
    cell_volume, V, seats, widthCharge, one_div, div_eq_inv_mul, mul_add]

omit [NeZero m] in
private theorem avg_projection (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j : Fin d) :
    (∑ x : Cell (d+1) m, frac (line (foot A i) j (i.removeNth x))^2) =
      (m:ℝ)*projMass (foot A i) j :=
  sum_remove i (fun x => frac (line (foot A i) j x)^2)

private theorem pair_at (hp : 1 < p) (A : Set (Cell (d+1) m))
    {i r : Fin (d+1)} {j l : Fin d} (hj : i.succAbove j = r) (hl : r.succAbove l = i) :
    2*V A ≤ C p A i j + C p A r l := by
  have hplane (x : Cell (d+1) m) :=
    (add_le_add (one_side hp A hj hl x) (one_side hp A hl hj x)).trans
      (show _ ≤ frac (line (foot A i) j (i.removeNth x))^2 +
        frac (line (foot A r) l (r.removeNth x))^2 by
        linarith only [sq_nonneg (frac (line (foot A i) j (i.removeNth x)) -
          frac (line (foot A r) l (r.removeNth x)))])
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hplane x
  rw [Finset.sum_add_distrib, avg_side, avg_side, Finset.sum_add_distrib, avg_projection,
    avg_projection, ← mul_add, ← mul_add] at hsum
  have h := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos m) : 0 < (m:ℝ))).mp hsum
  have hbad (E : Set (Cell d m)) (k : Fin d) : 0 ≤ projMass E k :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold C transfer
  linarith only [h, hbad (badBase (tracks A i)) j, hbad (badBase (tracks A r)) l]

theorem pair {d m : ℕ} [NeZero d] [NeZero m] {p : ℝ} (hp : 1 < p)
    (A : Set (Cell (d+1) m)) (i : Fin (d+1)) (j l : Fin d)
    (he : (i.succAbove j).succAbove l = i) :
    2*V A ≤ C p A i j + C p A (i.succAbove j) l :=
  pair_at hp A rfl he

end JointEntropy.Grid.Quart
