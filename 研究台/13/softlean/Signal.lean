/-
SPDX-License-Identifier: Apache-2.0
A quantitative one-letter witness. Unlike a compactness argument this gives
an explicit contraction factor common to all sufficiently noisy channels.
-/
import ActiveColumns

open Finset RankRead RankRead.Law
noncomputable section
namespace SoftPrice

/-- Entropy against a threshold d, valid even at zero. Weighting the logarithm
by x(1−x) will cost only a logarithm of the support size. -/
theorem entropy_split {x d : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hd : 0 < d) :
    -(x*Real.log x) ≤ d + (1-Real.log d) * (x*(1-x)) := by
  rcases hx.eq_or_lt with he | hp
  · simpa only [← he,zero_mul,neg_zero,mul_zero,add_zero] using hd.le
  have hr := sub_nonneg.mpr hx'
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hd hp)) hp.le
  rw [Real.log_div hd.ne' hp.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne',mul_one] at h₂
  have hu : (d-x)*(1-x) ≤ d := by
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ hp.le) hr).trans
      (mul_le_of_le_one_right hd.le (sub_le_self _ hp.le))
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_right h₂ hr,hu]

/-- Contraction factor for conditional entropy at least g on at most m labels. -/
def factor (m : ℕ) (g : ℝ) := 1 - g / (2 * (1 - Real.log (g / (2*m))))

variable {C X : Type} [Fintype C] [Fintype X]

theorem mass_one (p : Law X) (x : X) : p.mass x ≤ 1 :=
  (single_le_sum (fun y _ => p.nonneg y) (mem_univ x)).trans p.total.le

theorem var_shift (p : Law X) (f : X → ℝ) (a : ℝ) :
    variance p (fun x => f x - a) = variance p f := by
  rw [variance_centered,variance_centered,E_sub,E_const]
  exact p.E_congr fun x => by ring

variable [DecidableEq X]
def bit (x y : X) : ℝ := if y = x then 1 else 0

theorem bit_mean (p : Law X) (x : X) : p.E (bit x) = p.mass x := p.E_indicator x

theorem bit_variance (p : Law X) (x : X) :
    variance p (bit x) = p.mass x * (1-p.mass x) := by
  have he : (fun y => bit x y ^ 2) = bit x := by
    funext y
    unfold bit
    split <;> simp
  rw [variance,he,bit_mean]
  ring

namespace System
variable (s : System C X)

/-- A witness of a loss by a factor ρ, normalized by its actual variance. -/
def Witness (r : Rows C X) (ρ : ℝ) (z : X → ℝ) :=
  (s.marginal r).E z = 0 ∧ 0 < variance (s.marginal r) z ∧
    s.between r z ≤ ρ * variance (s.marginal r) z

def splitMass (r : Rows C X) (x : X) :=
  s.w.E (fun c => (r c).mass x * (1-(r c).mass x))

omit [DecidableEq X] in
theorem active_sum (r : Rows C X) (p : Law X) (hp : Dominates (s.marginal r) p)
    (g : ℝ → ℝ) (hg : g 0 = 0) :
    ∑ x : s.Active r, g (p.mass x.val) = ∑ x, g (p.mass x) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < (s.marginal r).mass x)
    (fun x => g (p.mass x))]
  refine (add_zero _).symm.trans ?_
  congr 1
  symm
  refine sum_eq_zero fun x _ => ?_
  have hz : p.mass x.val = 0 := le_antisymm
    (le_of_not_gt (fun h => x.property (hp _ h))) (p.nonneg _)
  rw [hz,hg]

omit [DecidableEq X] in
theorem card_limit (r : Rows C X) :
    s.inputNoise r ≤ Fintype.card (s.Active r) := by
  refine le_trans (s.w.E_mono (g := fun _ => (Fintype.card (s.Active r) : ℝ)) ?_) (E_const _ _).le
  intro c _
  rw [H,E,← sum_neg_distrib,← s.active_sum r _ (s.dom_marginal r c)
    (fun x => -(x*Real.log x)) (by simp)]
  calc
    _ ≤ ∑ _ : s.Active r, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rcases ((r c).nonneg x.val).eq_or_lt with hz|hp
      · simp [← hz]
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
      rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne',mul_one] at h
      linarith only [h,hp]
    _ = _ := by simp

omit [DecidableEq X] in
theorem entropy_by_split (r : Rows C X) {d : ℝ} (hd : 0 < d) :
    s.inputNoise r ≤ (Fintype.card (s.Active r) : ℝ) * d +
      (1-Real.log d) * ∑ x : s.Active r, s.splitMass r x.val := by
  calc
    _ ≤ s.w.E (fun c => ∑ x : s.Active r, (d + (1-Real.log d) *
        ((r c).mass x.val * (1-(r c).mass x.val)))) := by
      refine s.w.E_mono fun c _ => ?_
      rw [H,E,← sum_neg_distrib,← s.active_sum r _ (s.dom_marginal r c)
        (fun x => -(x*Real.log x)) (by simp)]
      exact sum_le_sum fun x _ => entropy_split ((r c).nonneg x.val) (mass_one _ _) hd
    _ = _ := by
      rw [E_sum s.w univ (fun (x : s.Active r) c => d +
        (1-Real.log d) * ((r c).mass x.val * (1-(r c).mass x.val)))]
      simp only [E_add,E_mul,E_const,splitMass,sum_add_distrib,← mul_sum,
        sum_const,card_univ,nsmul_eq_mul]

omit [DecidableEq X] in
theorem relative_split (r : Rows C X) {g : ℝ} {m : ℕ} (hg : 0 < g) (he : g ≤ s.inputNoise r)
    (hm : Fintype.card (s.Active r) ≤ m) :
    factor m g < 1 ∧ ∃ x : s.Active r,
      (1 - factor m g) * (s.marginal r).mass x.val ≤ s.splitMass r x.val := by
  have hm' : (Fintype.card (s.Active r) : ℝ) ≤ m := by exact_mod_cast hm
  have hgm := (he.trans (s.card_limit r)).trans hm'
  have hmp := hg.trans_le hgm
  let d := g / (2*m)
  have hd : 0 < d := div_pos hg (by positivity)
  have hd' : d ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<2*m)).mpr (by linarith only [hgm,hmp])
  have hc : 0 < 1 - Real.log d := sub_pos.mpr ((Real.log_nonpos hd.le hd').trans_lt one_pos)
  have hδ : 0 < 1 - factor m g := by
    rw [factor,sub_sub_cancel]
    exact div_pos hg (mul_pos (by norm_num) hc)
  refine ⟨sub_pos.mp hδ,?_⟩
  have h₀ : (m : ℝ)*d = g/2 := by unfold d; field_simp
  have hu : 1 - factor m g ≤ ∑ x : s.Active r, s.splitMass r x.val := by
    rw [factor,sub_sub_cancel]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 2) hc)).mpr
    linarith only [he,s.entropy_by_split r hd,mul_le_mul_of_nonneg_right hm' hd.le,h₀]
  have ht : ∑ x : s.Active r, (s.marginal r).mass x.val = 1 := by
    exact (s.active_sum r _ (fun _ h => h) id rfl).trans (s.marginal r).total
  by_contra! hsmall
  obtain ⟨x,hx⟩ := (s.marginal r).positive_atom
  have hlt := sum_lt_sum_of_nonempty
    (show (univ : Finset (s.Active r)).Nonempty from ⟨⟨x,hx⟩,mem_univ _⟩)
    (fun i _ => hsmall i)
  rw [← mul_sum,ht,mul_one] at hlt
  exact hlt.not_ge hu

theorem signal (r : Rows C X) {g : ℝ} {m : ℕ} (hg : 0 < g) (h : g ≤ s.inputNoise r)
    (hm : Fintype.card (s.Active r) ≤ m) :
    0 ≤ factor m g ∧ factor m g < 1 ∧ ∃ x : X,
      s.Witness r (factor m g) (fun y => bit x y - (s.marginal r).mass x) := by
  obtain ⟨hρ,x,hx⟩ := s.relative_split r hg h hm
  let p := s.marginal r
  let z := fun y => bit x.val y - p.mass x.val
  have he : p.E z = 0 := by rw [show z = _ from rfl,E_sub,bit_mean,E_const,sub_self]
  have hb : 0 ≤ s.between r z := variance_nonneg _ _
  have hv : variance p z = s.between r z + s.splitMass r x.val := by
    rw [show p = s.marginal r from rfl,s.decompose]
    refine congrArg (s.between r z + ·) (s.w.E_congr fun c => ?_)
    exact (var_shift (r c) (bit x.val) (p.mass x.val)).trans (bit_variance _ _)
  have hle : variance p z ≤ p.mass x.val := by
    rw [show variance p z = _ from var_shift p (bit x.val) (p.mass x.val),bit_variance]
    exact mul_le_of_le_one_right (p.nonneg _) (sub_le_self _ (p.nonneg _))
  have hs := (mul_pos (sub_pos.mpr hρ) x.property).trans_le hx
  have hpos : 0 < variance p z := hv.symm ▸ add_pos_of_nonneg_of_pos hb hs
  have hu : s.between r z ≤ factor m g * variance p z := by
    have hh := (mul_le_mul_of_nonneg_left hle (sub_pos.mpr hρ).le).trans hx
    linarith only [hh,hv]
  have ha := nonneg_of_mul_nonneg_left (hb.trans hu) hpos
  exact ⟨ha,hρ,x.val,he,hpos,hu⟩

omit [DecidableEq X] in
theorem noise_floor {θ : ℝ} (hθ : θ < 1) {r : Rows C X} (hr : s.Optimal θ r) :
    (s.price 1 - s.price θ) / (1-θ) ≤ s.inputNoise r := by
  apply (div_le_iff₀ (sub_pos.mpr hθ)).mpr
  have ht := s.price_le 1 hr.1
  rw [cost] at ht
  rw [← hr.2,cost]
  linarith only [ht]

def width := min (Fintype.card X) (Fintype.card C)

def rate (θ : ℝ) := factor (width (X := X) (C := C))
  ((s.price 1 - s.price θ) / (1-θ))

/-- A common factor depending on the price gap and only logarithmically
on the smaller of the record count and the label count. -/
theorem optimal_signal {θ : ℝ} (h₀ : 0 < θ) (hθ : θ < 1) (hgap : s.price θ < s.price 1)
    {r : Rows C X} (hr : s.Optimal θ r) :
    0 ≤ s.rate θ ∧ s.rate θ < 1 ∧ ∃ z, s.Witness r (s.rate θ) z := by
  have hg := div_pos (sub_pos.mpr hgap) (sub_pos.mpr hθ)
  have hm : Fintype.card (s.Active r) ≤ width (X := X) (C := C) :=
    le_min (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
      (s.support_bound h₀ hθ hr)
  obtain ⟨h₁,h₂,_,hx⟩ := s.signal r hg (s.noise_floor hθ hr) hm
  exact ⟨h₁,h₂,_,hx⟩

end System
end SoftPrice
