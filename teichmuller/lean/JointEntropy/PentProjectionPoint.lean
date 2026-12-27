import JointEntropy.PentProjectionLedger

noncomputable section
open Set MeasureTheory
namespace JointEntropy.Grid.PentProjection
open MinAxis Site Quart Cross
variable {m : ℕ} {p x : ℝ}


open Function Real
open scoped Classical
variable {n : ℕ} {A : Set (Cell n m)} {a : Cell n m}

def ξ (u : ℝ) := u - 1 - log u
def lift (x r : ℝ) := 2 * ξ (max 1 (√(x/r)))
def delta (A : Set (Cell n m)) (i j : Fin n) (a : Cell n m) :=
  log (rank (rangeAt A i j a) (a j) / frac (line A j a))
def excess4 (A : Set (Cell n m)) (i j k l : Fin n) (a : Cell n m) :=
  gain A i j a + gain A j k a + gain A k l a + gain A l i a - 4
def rest (A : Set (Cell n m)) (i j k l : Fin n) (a : Cell n m) :=
  excess4 A i j k l a - delta A l i a - delta A j k a

theorem range_le (ha : a ∈ A) (i j : Fin n) :
    0 < frac (rangeAt A i j a) ∧ frac (line A j a) ≤ frac (rangeAt A i j a) := by
  have h : frac (line A j a) ≤ frac (rangeAt A i j a) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (ncard_le_ncard (line_sub _ _ _ _))) (Nat.cast_nonneg _)
  exact ⟨(positive_line ha j).trans_le h,h⟩

theorem point_rank (ha : a ∈ A) (i j : Fin n) :
    0 < rank (rangeAt A i j a) (a j) := (range_le ha i j).1.trans_le (rank_ge _ _)

theorem delta_eq (ha : a ∈ A) (i j : Fin n) :
    delta A i j a = internal A i j a + external A i j a := by
  unfold delta internal external
  rw [log_div (point_rank ha i j).ne' (positive_line ha j).ne',
    log_div (range_le ha i j).1.ne' (positive_line ha j).ne',
    log_div (point_rank ha i j).ne' (range_le ha i j).1.ne']
  ring

theorem delta_nonneg (ha : a ∈ A) (i j : Fin n) : 0 ≤ delta A i j a :=
  log_nonneg ((one_le_div (positive_line ha j)).mpr ((range_le ha i j).2.trans (rank_ge _ _)))

theorem ξ_nonneg {v : ℝ} (hv : 0 < v) : 0 ≤ ξ v := sub_nonneg.mpr (log_le_sub_one_of_pos hv)

theorem paired {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : t ≤ u*v) :
    2*ξ (max 1 (√t)) ≤ ξ u + ξ v := by
  rcases le_total (√t) 1 with h|h
  · rw [max_eq_left h]
    have hz : ξ 1 = 0 := by simp [ξ]
    rw [hz,mul_zero]
    exact add_nonneg (ξ_nonneg hu) (ξ_nonneg hv)
  rw [max_eq_right h]
  have hs := sqrt_le_sqrt ht
  have hpos : 0 < √t := zero_lt_one.trans_le h
  have he := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr (mul_pos hu hv)) hpos)
  rw [log_div (sqrt_pos.mpr (mul_pos hu hv)).ne' hpos.ne',log_sqrt (mul_pos hu hv).le,
    log_mul hu.ne' hv.ne'] at he
  have h₁ : √(u*v)/√t-1 ≤ √(u*v)-√t := by
    rw [div_sub_one hpos.ne']
    exact div_le_self (sub_nonneg.mpr hs) h
  have h₂ : 2*√(u*v) ≤ u+v := by
    rw [sqrt_mul hu.le]
    linarith only [sq_nonneg (√u-√v),sq_sqrt hu.le,sq_sqrt hv.le]
  unfold ξ
  linarith only [he,h₁,h₂]

private theorem gain_pos (ha : a ∈ A) (i j : Fin n) : 0 < gain A i j a :=
  div_pos (point_rank ha i j) (positive_line ha i)

private theorem gain_eq (ha : a ∈ A) (i j : Fin n) :
    gain A i j a - 1 = ξ (gain A i j a) + delta A i j a +
      log (frac (line A j a)) - log (frac (line A i a)) := by
  unfold ξ gain delta
  rw [log_div (point_rank ha i j).ne' (positive_line ha i).ne',
    log_div (point_rank ha i j).ne' (positive_line ha j).ne']
  ring

theorem rest_bound (ha : a ∈ A) (i j k l : Fin n) (hx : x ∈ segment (a i)) :
    ξ (gain A j k a) + log (rank (line A j a) (a j) / frac (line A j a)) +
      lift x (frac (line A k a)) ≤ rest A i j k l a := by
  have hi := positive_line ha i
  have hj := positive_line ha j
  have hk := positive_line ha k
  have hl := positive_line ha l
  have hpair : x / frac (line A k a) ≤ gain A k l a * gain A l i a := by
    unfold gain
    rw [div_mul_div_comm,div_le_div_iff₀ hk (mul_pos hk hl)]
    have h₁ : x ≤ rank (rangeAt A l i a) (a i) := (show x ≤ edgeTop (a i) from hx.2.le).trans
      (rank_edge _ _)
    have h₂ := (range_le ha k l).2.trans (rank_ge _ (a l))
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₁ (segment_sub _ hx).1.le
      (point_rank ha k l).le) hk.le]
  have hq : log (rank (line A j a) (a j) / frac (line A j a)) ≤ delta A i j a :=
    log_le_log (div_pos (hj.trans_le (rank_ge _ _)) hj)
      (div_le_div_of_nonneg_right (rank_mono (line_sub _ _ _ _) _) hj.le)
  unfold lift rest excess4
  linarith only [gain_eq ha i j,gain_eq ha j k,gain_eq ha k l,gain_eq ha l i,hq,
    delta_nonneg ha k l,ξ_nonneg (gain_pos ha i j),paired (gain_pos ha k l) (gain_pos ha l i) hpair]

def dueAt (x : ℝ) (I J : Rows m) (y z : Fin m) :=
  ξ (rank (deck I) z / frac (I z)) + log (rank (I z) y / frac (I z)) + lift x (frac (J y))
def H (I J : Rows m) (y : Fin m) := log (frac (deck I) / frac (J y))
def Δ (I J : Rows m) (y z : Fin m) := log (rank (deck I) z / frac (J y))

theorem plane_eq (A : Set (Cell n m)) (a : Cell n m) {i j k l : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (hx : x ∈ segment (a i)) (y z : Fin m)
    (hy : y ∈ plane A a j k z) :
    let b := MinAxis.point a j k y z
    let I := plane A a j k
    let J := plane A a k j
    dueAt x I J y z ≤ rest A i j k l b ∧ H I J y = internal A j k b ∧ Δ I J y z = delta A j k b := by
  intro b I J
  have hb : b ∈ A := by
    change update (update a k z) j y ∈ A at hy
    rw [update_comm hjk.symm] at hy
    exact hy
  have hi : b i = a i := by simp [b,MinAxis.point,update_of_ne hki.symm,update_of_ne hij]
  have hj : b j = y := by simp [b,MinAxis.point,update_of_ne hjk]
  have hk : b k = z := by simp [b,MinAxis.point]
  have hrow : line A j b = I z := by
    unfold b MinAxis.point
    rw [update_comm hjk,line_update]
    rfl
  have hcol : line A k b = J y := by
    unfold b MinAxis.point
    rw [line_update]
    rfl
  have hdeck : rangeAt A j k b = deck I := by
    ext t
    change nz (line A j (update (update (update a j y) k z) k t)) ↔ nz (I t)
    rw [update_idem,update_comm hjk,line_update]
    rfl
  have he := rest_bound hb i j k l (show x ∈ segment (b i) by rw [hi]; exact hx)
  rw [gain, hdeck,hk,hrow,hj,hcol] at he
  exact ⟨he,by rw [internal,hdeck,hcol]; rfl,by rw [delta,hdeck,hk,hcol]; rfl⟩

end JointEntropy.Grid.PentProjection
