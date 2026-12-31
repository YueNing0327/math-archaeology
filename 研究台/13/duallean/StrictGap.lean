/-
SPDX-License-Identifier: Apache-2.0
A finite posterior cannot equal a positive-slope random softmax almost surely.
The proof only needs boxes of positive product measure, not a density formula.
-/
import Legendre

open Finset Filter MeasureTheory RankRead RankRead.Law SoftPrice
noncomputable section
namespace DualClock
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem clock_spread {i j : Fin n} (hij : i ≠ j) (B : ℝ) {P : Sample n → Prop}
    (hp : ∀ᵐ ω ∂clock n, P ω) :
    ∃ ω : Sample n, B < G ω i - G ω j ∧ P ω := by
  let T := fun k : Fin n => if k = i then Set.Ioi B else Set.Iic 0
  have hbox : 0 < clock n (Set.univ.pi T) := by
    rw [clock,Measure.pi_pi]
    refine pos_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun k _ => ne_of_gt ?_)
    unfold T
    split
    · rw [← Set.compl_Iic,prob_compl_eq_one_sub measurableSet_Iic,raw_cdf]
      exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr
        (neg_lt_zero.mpr (Real.exp_pos _))))
    · rw [raw_cdf]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  obtain ⟨ω,hω,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hbox.ne'
    (ae_restrict_of_ae hp)
  have hi : B < ω i := by simpa [T] using (hω i (Set.mem_univ _))
  have hj : ω j ≤ 0 := by simpa [T,hij.symm] using (hω j (Set.mem_univ _))
  exact ⟨ω,by unfold G; linarith only [hi,hj],h⟩

theorem two_labels {p : Law (Fin n)} (h : 0 < p.H) : ∃ i j : Fin n, i ≠ j := by
  have hn : 1 < n := by
    by_contra! hn
    have hle : (n : ℝ) ≤ 1 := by exact_mod_cast hn
    exact h.not_ge ((entropy_cap _).trans (Real.log_nonpos (Nat.cast_nonneg n) hle))
  exact ⟨⟨0,by omega⟩,⟨1,hn⟩,by simp⟩

theorem log_ratio (z : Fin n → ℝ) (s : ℝ) (ω : Sample n) (i j : Fin n) :
    Real.log ((sigma (logits z s ω)).mass i) - Real.log ((sigma (logits z s ω)).mass j) =
      z i-z j+s*(G ω i-G ω j) := by
  simp only [sigma,Real.log_exp,logits]
  ring

theorem excess_positive {U : Type} [Fintype U] (P : Partition n U)
    (q : U → Law (Fin n)) (z : Fin n → ℝ) {s : ℝ} (hs : 0 < s) {i j : Fin n} (hij : i ≠ j) :
    0 < P.excess q z s := by
  refine lt_of_le_of_ne (P.excess_nonneg _ _ _) ?_
  intro h
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => kl_nonneg _ _)
    (P.integrable_excess q z s)).mp h.symm
  let r := fun u => Real.log ((q u).mass i) - Real.log ((q u).mass j)
  obtain ⟨u,_⟩ := P.law.positive_atom
  obtain ⟨k,_,hk⟩ := exists_max_image univ r ⟨u,mem_univ _⟩
  obtain ⟨ω,hω,he⟩ := clock_spread hij ((r k-(z i-z j))/s) ha
  have hq := (kl_zero _ _).mp he
  have hh : r (P.code ω) = z i-z j+s*(G ω i-G ω j) := by
    unfold r
    rw [hq,log_ratio]
  have hg := hk (P.code ω) (mem_univ _)
  linarith only [hh,hg,(div_lt_iff₀ hs).mp hω]

theorem strict_cost {C : Type} [Fintype C] [DecidableEq C] (m : Model C n)
    (hp : ∀ i, 0 < m.marginal.mass i) (hd : 0 < m.noise) (hu : m.noise < m.marginal.H) :
    m.Hstar < frontier m.marginal m.noise := by
  obtain ⟨i,j,hij⟩ := two_labels (hd.trans hu)
  obtain ⟨z,s,hs,he⟩ := interior_contact _ hp hd hu
  obtain ⟨hl,hn,_⟩ := m.clock_ledger z s
  have hg := excess_positive (assignment m.row) (output m.w (fun f => f)) z hs hij
  linarith only [he,hl,hn,hg]

theorem interior_unattained (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i)
    {d : ℝ} (hd : 0 < d) (hu : d < p.H) : frontier p d ∉ costs p d := by
  rintro ⟨C,hC,dC,m,_,rfl,rfl,he⟩
  exact (strict_cost m hp hd hu).ne he

def exactLabel (p : Law (Fin n)) : Model (Fin n) n where
  w := p
  row i := sure i
  allow i x := x = i
  good i x h := by
    by_contra hn
    simp only [sure,ite_eq_right (Ne.symm hn),lt_self_iff_false] at h

theorem endpoints (p : Law (Fin n)) (hp : ∀ i, 0 < p.mass i) :
    p.H ∈ costs p 0 ∧ 0 ∈ costs p p.H := by
  constructor
  · let m := exactLabel p
    have hm : m.marginal = p := by
      refine by_E fun f => ?_
      rw [Model.marginal,E_mix]
      exact p.E_congr fun x => sure_E x f
    have hd : m.noise = 0 := by simp only [m,exactLabel,Model.noise,sure_H,E_const]
    have hh : p.H ≤ m.M := by
      obtain ⟨f,hf,he⟩ := m.fixed_attained
      have hid : f = id := funext hf
      have hi : p.push id = p := by apply by_E; intro g; rw [E_push]; rfl
      rw [← he,Model.cost,hid,show m.w = p from rfl,hi]
    have hu : m.Hstar ≤ frontier p 0 :=
      le_csSup (costs_bounded _ _) ⟨_,_,_,m,hp,hm,hd,rfl⟩
    rw [frontier_zero _ hp] at hu
    exact ⟨_,_,_,m,hp,hm,hd,le_antisymm hu (hh.trans m.M_le_Hstar)⟩
  · let m := constant p
    have hw : m.positive := fun _ => by simp [m,constant,channel,flat]
    have hu : m.Hstar ≤ frontier p p.H := le_csSup (costs_bounded _ _)
      ⟨Unit,inferInstance,inferInstance,m,hw,constant_marginal _,constant_noise _,rfl⟩
    rw [frontier_H _ hp] at hu
    have hl := m.score_lower (test_zero _)
    rw [show m.earned 0 = 0 from constant_zero p] at hl
    exact ⟨Unit,inferInstance,inferInstance,m,hw,constant_marginal _,constant_noise _,
      le_antisymm hu hl⟩

end DualClock
