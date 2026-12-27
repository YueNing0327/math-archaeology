import JointEntropy.SiteLocalDefs
import JointEntropy.SiteJoinAnti

/-! Rank-chain (8): the loss on every omitted grid cell is bounded
by the corresponding fraction of the merged loss. Secant slopes also
handle zero as an endpoint, without differentiating a singular root. -/
namespace JointEntropy.Grid.Site
open Real Set Ramp
open scoped Classical

private theorem smaller_increment {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ici 0) f)
    {x y a b r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hxa : x ≤ a) (hyb : y ≤ b)
    (hr : 0 < r) (hd : b-a = r*(y-x)) : f b - f a ≤ r*(f y - f x) := by
  rcases hxy.eq_or_lt with h|h
  · rw [h, sub_self, mul_zero] at hd
    rw [h, sub_eq_zero.mp hd, sub_self, sub_self, mul_zero]
  have hab : a < b := sub_pos.mp (hd.symm ▸ mul_pos hr (sub_pos.mpr h))
  have hb := mem_Ici.mpr (hx.trans (h.le.trans hyb))
  have h₁ := hf.antitoneOn_slope_gt (mem_Ici.mpr hx)
    ⟨hx.trans h.le,h⟩ ⟨hb,h.trans_le hyb⟩ hyb
  have h₂ := hf.antitoneOn_slope_lt hb ⟨hx,h.trans_le hyb⟩ ⟨hx.trans hxa, hab⟩ hxa
  rw [slope_comm f b a, slope_comm f b x] at h₂
  have h₃ := h₂.trans h₁
  rw [slope_def_field, slope_def_field, div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr h),
    hd, ← mul_assoc, mul_comm (f y - f x)] at h₃
  exact le_of_mul_le_mul_right h₃ (sub_pos.mpr h)

variable {d m : ℕ} {p t : ℝ} {c : Pt (d+1)}

private theorem fixed_sum (p : ℝ) (hc : 0 ≤ c) (k : Fin (d+1)) (ht : 0 < t) (y : Pt d) :
    powerSum p c (k.insertNth t y) =
      c k*t^p + (1+c k)*powerSum p (merged c k) y := by
  have h := powerSum_merged p hc k y
  rw [powerSum_insert, abs_one, one_rpow] at h
  rw [powerSum_insert, abs_of_pos ht]
  linarith only [h]

private theorem root_increment (hp : 1 < p) (hc : 0 ≤ c) (k : Fin (d+1))
    (ht : 0 < t) (y : Pt d) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ t) :
    rootCost p c v (k.insertNth t y) - rootCost p c u (k.insertNth t y) ≤
      (1-tilt c k)*(boost p c k*rootCost p (merged c k) v y -
        boost p c k*rootCost p (merged c k) u y) := by
  have hk : 0 ≤ c k := hc k
  have hn : 0 < 1+c k := by positivity
  have hp' := zero_lt_one.trans hp
  have hz := powerSum_nonneg p (merged_nonneg hc k) y
  have hm {s : ℝ} (hs : 0 ≤ s) :
      boost p c k * rootCost p (merged c k) s y =
        ((1+c k)*(s^p + powerSum p (merged c k) y))^(1/p) :=
    (mul_rpow hn.le (add_nonneg (rpow_nonneg hs _) hz)).symm
  rw [hm (hu.trans huv), hm hu, rootCost, rootCost, fixed_sum p hc k ht y]
  refine smaller_increment (concaveOn_rpow (div_nonneg zero_le_one hp'.le)
    ((div_le_one hp').mpr hp.le)) (mul_nonneg hn.le (add_nonneg (rpow_nonneg hu p) hz))
      (mul_le_mul_of_nonneg_left (add_le_add (rpow_le_rpow hu huv hp'.le) le_rfl) hn.le)
      ?_ ?_ ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left (rpow_le_rpow hu (huv.trans hv) hp'.le) hk]
  · linarith only [mul_le_mul_of_nonneg_left (rpow_le_rpow (hu.trans huv) hv hp'.le) hk]
  · exact sub_pos.mpr ((div_lt_one hn).mpr (lt_add_of_pos_left _ zero_lt_one))
  · unfold tilt
    field_simp
    ring

private theorem join_sub (A : Set (Fin m)) (w v : ℝ → ℝ) (a t : ℝ) :
    join A (fun s => w s - a*v s) t = join A w t - a * join A v t := by
  have he (x y : ℝ) : w x-a*v x-(w y-a*v y) = (w x-w y)-a*(v x-v y) := by ring
  simp only [join, he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Rank-chain (8), for a possibly empty set of occupied cells and an
arbitrary positive cutoff, including cutoffs past the end of the grid. -/
theorem join_mix [NeZero m] (hp : 1 < p) (hc : 0 ≤ c) (k : Fin (d+1))
    (A : Set (Fin m)) (ht : 0 < t) (y : Pt d) :
    let θ := tilt c k
    let b := merged c k
    boost p c k*((1-θ)*tab p b A y t + θ*rootCost p b t y) ≤
      tab p c A (k.insertNth t y) t := by
  let w := fun s => rootCost p c s (k.insertNth t y)
  let v := fun s => rootCost p (merged c k) s y
  let a := boost p c k * (1-tilt c k)
  have hm : AntitoneOn (fun s => w s-a*v s) (Icc 0 t) := by
    intro x hx z hz hxz
    dsimp only [w, v, a]
    linarith only [root_increment hp hc k ht y hx.1 hxz hz.2]
  have h := join_antitone A ht hm
  rw [join_sub] at h
  have hb := merged_root_mix hp.le hc k ht.le ht.le y
  dsimp only [w,v,a] at h
  dsimp only [tab] at hb ⊢
  linarith only [h,hb]

end JointEntropy.Grid.Site
