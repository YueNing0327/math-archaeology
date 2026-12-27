import JointEntropy.PentNormalPayout
open Set Real MeasureTheory Teichmuller
open scoped Classical
noncomputable section
namespace JointEntropy.Grid.Pent
open Quart Site
variable {m : ℕ} [NeZero m] {p : ℝ}
omit [NeZero m] in
private theorem terminal_plane (I : Rows m) :
    (∑ y, pay D₁ (I y))/(m:ℝ) = 2*frac (deck I)-2*sheetArea I := by
  have h (y : Fin m) : pay D₁ (I y) = (deck I).indicator (fun _ => (2:ℝ)) y-2*frac (I y) := by
    by_cases hy : y ∈ deck I
    · have hh : 0 < frac (I y) := hy
      rw [indicator_of_mem hy,pay,D₁,mul_sub,mul_div_cancel₀ _ hh.ne',mul_comm]
    · have hh := le_antisymm (not_lt.mp (show ¬0 < frac (I y) from hy)) (frac_mem (I y)).1
      simp [pay,hh,hy]
  simp_rw [h]
  rw [Finset.sum_sub_distrib,sub_div,mean_indicator,← Finset.mul_sum,mul_div_assoc,sheetArea,mul_comm]

theorem exit_plane (hp : 1 < p) (I : Rows m) :
    (∑ y, pay D₂ (I y))/(m:ℝ) ≤ planePrice p I - sheetArea I + (∑ x, pay D₁ (col I x))/(m:ℝ) := by
  rw [terminal_plane,← sheet_eq I (col I) (fun _ _ => Iff.rfl)]
  have he := exit_budget I
  have hf := plane_floor hp I
  dsimp only at he hf
  linarith only [he,hf]

theorem exit_site (hp : 1 < p) (A : Set (Cell 4 m)) (i : Fin 4) (j : Fin 3) :
    pi₂ A i ≤ Site.Aprice p A i j - V A + pi₁ A (i.succAbove j) := by
  obtain ⟨_,hv,_,hi,_⟩ := Quart.lift hp A i j D₂
  have he := (Quart.lift hp A i j D₁).2.2.2.2
  rw [price_matrix,hv,pi₂,pi₁,hi,he]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => exit_plane hp (matrix A i j x))

end JointEntropy.Grid.Pent
