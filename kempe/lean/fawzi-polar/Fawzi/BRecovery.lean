import Fawzi.BKernel
import Fawzi.BCramer

/-! # B: uniqueness and a projective rational inverse
Impose symmetry by additional rows. Multiply the constant rows by a
nonvanishing entry of the normal to preserve homogeneity under row operations.
-/

noncomputable section
namespace Fawzi.B

open Matrix MvPolynomial

variable {K : Type*} [Field K] {m h : ℕ} {ι : Type*}

theorem normal_kernel_trivial [CharZero K] {Z N : Matrix (Fin m) (Fin m) K}
    (hZ : Z.IsSymm) (hzero : MomentZero Z h)
    (hrank : m ≤ 2 * h + N.rank) (hann : N * Z = 0) : Z = 0 := by
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hann
  rw [Fintype.card_fin] at hr
  by_contra hn
  have := rank_gt_of_momentZero hZ hzero hn
  omega

theorem unique_of_normal [CharZero K] (L : Matrix (Fin m) (Fin m) K →ₗ[K] (ι → K))
    (hL : ∀ Z, Z.IsSymm → L Z = 0 → MomentZero Z h)
    {Y Z N : Matrix (Fin m) (Fin m) K} (hrank : m ≤ 2 * h + N.rank)
    (hY : Y.IsSymm) (hZ : Z.IsSymm) (he : L Y = L Z)
    (hNY : N * Y = 0) (hNZ : N * Z = 0) : Y = Z := by
  apply sub_eq_zero.mp
  have hs := hY.sub hZ
  exact normal_kernel_trivial hs (hL _ hs (by rw [map_sub, he, sub_self])) hrank
    (by rw [Matrix.mul_sub, hNY, hNZ, sub_self])

namespace Recovery

abbrev Entry (m : ℕ) := Fin m × Fin m
abbrev Row (m : ℕ) (ι : Type*) := ι ⊕ (Entry m ⊕ Entry m)

def unpack (v : Entry m → K) : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => v (i, j)

def system (L : Matrix (Fin m) (Fin m) K →ₗ[K] (ι → K))
    (N : Matrix (Fin m) (Fin m) K) (g : K) :
    (Entry m → K) →ₗ[K] (Row m ι → K) where
  toFun v := Sum.elim (g • L (unpack v)) (Sum.elim
    (fun e => g * (v e.swap - v e)) (fun e => (N * unpack v) e.1 e.2))
  map_add' v w := by
    have hv : unpack (v + w) = unpack v + unpack w := rfl
    funext i
    rcases i with i | (e | e) <;>
      simp [hv, add_sub_add_comm, mul_add]
  map_smul' c v := by
    have hv : unpack (c • v) = c • unpack v := rfl
    funext i
    rcases i with i | (e | e) <;>
      simp [hv, mul_left_comm g c, ← mul_sub]

def coefficients (L : Matrix (Fin m) (Fin m) K →ₗ[K] (ι → K))
    (N : Matrix (Fin m) (Fin m) (MvPolynomial ι K)) (g : MvPolynomial ι K) :
    Matrix (Row m ι) (Entry m) (MvPolynomial ι K) :=
  Matrix.of fun r j =>
    let v : Entry m → K := Pi.single j 1
    Sum.elim (fun i => C (L (unpack v) i) * g)
      (Sum.elim (fun e => C (v e.swap - v e) * g)
        (fun e => ∑ k, C (v (k, e.2)) * N e.1 k)) r

def rightSide (g : MvPolynomial ι K) : Row m ι → MvPolynomial ι K :=
  Sum.elim (fun i => g * X i) (fun _ => 0)

variable (L : Matrix (Fin m) (Fin m) K →ₗ[K] (ι → K))
    (N : Matrix (Fin m) (Fin m) (MvPolynomial ι K)) (g : MvPolynomial ι K)

theorem coefficients_homogeneous {d : ℕ} (hN : ∀ i j, (N i j).IsHomogeneous d)
    (hg : g.IsHomogeneous d) (r : Row m ι) (j : Entry m) :
    (coefficients L N g r j).IsHomogeneous d := by
  rcases r with i | (e | e)
  · exact hg.C_mul _
  · exact hg.C_mul _
  · simp only [coefficients, Matrix.of_apply, Sum.elim_inr]
    apply IsHomogeneous.sum
    intro k _
    exact (hN _ k).C_mul _

theorem rightSide_homogeneous {d : ℕ} (hg : g.IsHomogeneous d) (r : Row m ι) :
    (rightSide g r).IsHomogeneous (d + 1) := by
  rcases r with i | e
  · exact hg.mul (isHomogeneous_X _ _)
  · exact isHomogeneous_zero ι K _

theorem eval_coefficients (z : ι → K) :
    (coefficients L N g).map (eval z) =
      LinearMap.toMatrix' (system L (N.map (eval z)) (eval z g)) := by
  ext r j
  rcases r with i | (e | e)
  · simp [coefficients, LinearMap.toMatrix'_apply, system, mul_comm]
  · simp [coefficients, LinearMap.toMatrix'_apply, system, mul_comm]
  · simp [coefficients, LinearMap.toMatrix'_apply, system, Matrix.mul_apply, unpack, mul_comm]

theorem full_column_rank [CharZero K]
    (hL : ∀ Z, Z.IsSymm → L Z = 0 → MomentZero Z h)
    (z : ι → K) (hrank : m ≤ 2 * h + (N.map (eval z)).rank) (hg : eval z g ≠ 0)
    (v : Entry m → K) (hv : (coefficients L N g).map (eval z) *ᵥ v = 0) :
    v = 0 := by
  rw [eval_coefficients, LinearMap.toMatrix'_mulVec] at hv
  have hs : (unpack v).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (congrFun hv (Sum.inr (Sum.inl (i,j))))).resolve_left hg)
  have hl : L (unpack v) = 0 := by
    funext i
    exact (mul_eq_zero.mp (congrFun hv (Sum.inl i))).resolve_left hg
  have hn : N.map (eval z) * unpack v = 0 := by
    ext i j
    exact congrFun hv (Sum.inr (Sum.inr (i,j)))
  have hz := normal_kernel_trivial hs (hL _ hs hl) hrank hn
  funext e
  exact congrArg (fun A : Matrix (Fin m) (Fin m) K => A e.1 e.2) hz

theorem is_solution (Y : Matrix (Fin m) (Fin m) K) (hs : Y.IsSymm)
    (hn : N.map (eval (L Y)) * Y = 0) :
    (coefficients L N g).map (eval (L Y)) *ᵥ (fun e => Y e.1 e.2) =
      eval (L Y) ∘ (rightSide g (m := m)) := by
  rw [eval_coefficients, LinearMap.toMatrix'_mulVec]
  have he : unpack (fun e : Entry m => Y e.1 e.2) = Y := rfl
  funext r
  rcases r with i | (e | e)
  · simp [system, he, rightSide]
  · simp [system, rightSide, hs.apply e.1 e.2]
  · simp [system, he, rightSide, hn]

end Recovery

open Recovery in
theorem recover_of_normal [CharZero K] [Fintype ι]
    (L : Matrix (Fin m) (Fin m) K →ₗ[K] (ι → K))
    (hL : ∀ Z, Z.IsSymm → L Z = 0 → MomentZero Z h)
    (N : Matrix (Fin m) (Fin m) (MvPolynomial ι K)) {d : ℕ}
    (hN : ∀ i j, (N i j).IsHomogeneous d) (z₀ : ι → K)
    (hm : 2 * h < m) (hrank : m ≤ 2 * h + (N.map (eval z₀)).rank) :
    ∃ (Δ : MvPolynomial ι K) (Q : Matrix (Fin m) (Fin m) (MvPolynomial ι K)),
      Δ.IsHomogeneous (m * m * d) ∧
      (∀ i j, (Q i j).IsHomogeneous (m * m * d + 1)) ∧
      eval z₀ Δ ≠ 0 ∧
      ∀ Y : Matrix (Fin m) (Fin m) K, Y.IsSymm → N.map (eval (L Y)) * Y = 0 →
        ∀ i j, eval (L Y) (Q i j) = eval (L Y) Δ * Y i j := by
  have hex : ∃ i j, eval z₀ (N i j) ≠ 0 := by
    by_contra! hn
    have he : N.map (eval z₀) = 0 := by ext i j; exact hn i j
    rw [he, Matrix.rank_zero] at hrank
    omega
  obtain ⟨i, j, hg⟩ := hex
  let g := N i j
  obtain ⟨Δ, Q, hΔ, hQ, hne, hrec⟩ :=
    homogeneous_cramer (coefficients L N g) (rightSide g)
      (coefficients_homogeneous L N g hN (hN i j))
      (rightSide_homogeneous g (hN i j)) z₀
      (full_column_rank L N g hL z₀ hrank hg)
  refine ⟨Δ, Matrix.of fun a b => Q (a, b), ?_, ?_, hne, ?_⟩
  · simpa [Entry] using hΔ
  · intro a b
    simpa [Entry] using hQ (a, b)
  · intro Y hs hann a b
    exact hrec (L Y) _ (is_solution L N g Y hs hann) (a,b)

end Fawzi.B

