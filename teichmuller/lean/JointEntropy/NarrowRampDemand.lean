import JointEntropy.NarrowRampDefs

/-! Right rate of the summed projection demand. Terms from a changing
strand stay on its original axis. The other terms are reindexed by the
entering face, with its original ambient prices, before induction. -/
open Set Function
open scoped Classical
namespace JointEntropy.Grid.Narrow.Ramp
open JointEntropy.Grid.Ramp hiding quote price band plane invoiceLine net prices dues demand
  Claim speed planeRate sliced drate penalty sliced_eq demand_jet prices_one demand_eq

variable {d m : ℕ}

/-- On a face normal to k the surviving prices still have the original
ambient indices k.succAbove j. -/
theorem sliced_eq (p : ℝ) (P : Low.Tariff) (c : Pt (d+1)) (k : Fin (d+1)) (f : Cell d m → ℝ) (t : ℝ) :
    sliced p P c k f t =
      ∑ j : Fin d, (qMean p c (k.succAbove j) * projection (active f 0) j t -
        qHat p c (k.succAbove j) * (projection (active f 0) j t - prices P f j t)) := by
  unfold sliced
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (x : Cell d m) : deck (strand f j x) = line (active f 0) j x := rfl
  simp only [projection, prices, axes, net, he, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

private theorem sliced_sum (p : ℝ) (P : Low.Tariff) (c : Pt (d+1)) (f : Cell (d+1) m → ℝ)
    (i : Fin m) (t : ℝ) :
    (∑ k, ∑ l, otherAxes k l i t (fun x => net p P c k (strand f k x) t)) =
      ∑ l, sliced p P c l (onFace f l i) t := by
  rw [sum_otherAxes i t (fun k x => net p P c k (strand f k x) t)]
  have he (l : Fin (d+1)) (j : Fin d) (x : Cell d m) :
      strand f (l.succAbove j) (l.insertNth i x) = strand (onFace f l i) j x := by
    funext a
    simp only [strand, onFace, Fin.insertNth_update]
  simp only [sliced, he]

variable [NeZero m]

private theorem direct_axis (p : ℝ) (P : Low.Tariff) (c : Pt (d+1)) (f : Cell (d+1) m → ℝ)
    (k : Fin (d+1)) (i : Fin m) (t : ℝ) :
    axes k t (fun x =>
      (if 0 < f (update x k i) then 2*qMean p c k*t else 0) -
        qHat p c k * invoiceLine P (line (active f t) k x) t) =
      2*qMean p c k*(t*totalArea (active (onFace f k i) 0) t) -
        qHat p c k * dues P (active f t) k t := by
  have he : axes k t (fun x => if 0 < f (update x k i) then 2*qMean p c k*t else 0) =
      2*qMean p c k*(t*totalArea (active (onFace f k i) 0) t) := by
    rw [axes_eq _ _ _ (fun x a b => by simp only [Fin.update_insertNth]) i,
        totalArea, weightSum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.update_insertNth, indicator_apply, active, onFace, mem_ofPred_eq]
    split <;> ring
  rw [← he]
  simp only [dues, axes, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

theorem demand_jet {p : ℝ} {P : Low.Tariff} {c : Pt (d+1)} {f : Cell (d+1) m → ℝ}
    {i : Fin m} {t : ℝ} (h : t ∈ segment i)
    (hj : ∀ k x, Jet (net p P c k (strand f k x)) t
      ((if 0 < f (update x k i) then 2*qMean p c k*t else 0) -
        qHat p c k * invoiceLine P (line (active f t) k x) t)) :
    Jet (demand p P c f) t (drate p P c f i t) := by
  have hd := jet_sum Finset.univ fun k _ => axes_jet h k (hj k)
  simp only [direct_axis] at hd
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sliced_sum] at hd
  rw [drate, Finset.sum_add_distrib, add_sub_right_comm]
  exact hd

end JointEntropy.Grid.Narrow.Ramp
