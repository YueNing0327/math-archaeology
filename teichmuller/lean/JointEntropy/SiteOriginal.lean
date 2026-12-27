import JointEntropy.SiteWall
import JointEntropy.SiteVirtual

/-! Position projection (6), by clipping every real track at the same
physical radius. Empty tracks may still have a paid virtual base. -/
open Set MeasureTheory
namespace JointEntropy.Grid.Site
open Ramp
variable {d m : ℕ} [NeZero m] {p : ℝ}

theorem virtual_step (hp : 1<p) (ih : Virtual d m p) : Virtual (d+1) m p := by
  intro c hc D f hf u hu
  let F (s : ℝ) := gMean p c * widthSum f s + value 0 (qMean p c) D s +
      -(∑ k, qHat p c k * lossCost p f k s) + -virtual p c D f s
  have hv : Continuous (value 0 (qMean p c) D) :=
    (continuous_const.mul (area_cont D)).add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (proj_cont D k))
  have hcont : Continuous F :=
    (((continuous_const.mul (width_cont f)).add hv).add
      (continuous_finsetSum _ fun k _ => continuous_const.mul (cost_cont hp f k)).neg).add
        (virtual_cont hp c D f).neg
  have hmono : AntitoneOn F (Icc 0 1) := by
    refine jet_mono hcont.continuousOn (knots (fun _ : Cell (d+1) m => 0)) ?_
    intro t ht he
    obtain ⟨⟨i,hi⟩,_⟩ := away ht he
    have h₁ := jet_of_deriv ((width_deriv_all f hi).const_mul (gMean p c))
    have h₂ := value_jet (g := 0) (q := qMean p c) (qMean_pos p hc) D hi
    have h₃ := jet_of_deriv (cost_sum_deriv hp f (qHat p c) hi).neg
    have h₄ := jet_of_deriv (virtual_deriv hp hc hf hi).neg
    refine (((h₁.add h₂).add h₃).add h₄).mono ?_
    have hts : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.le⟩
    linarith only [normal_face hp hc (sectionAt f i) hts,side_sum hp hc ih hf i hts]
  have h := hmono (left_mem_Icc.mpr zero_le_one) hu hu.1
  simp only [F,value,zero_mul,zero_add,proj_zero,cost_zero,virtual_zero,width_zero,
    mul_zero,Finset.sum_const_zero,neg_zero,add_zero] at h
  rw [bill,Finset.sum_sub_distrib]
  linarith only [h]

theorem original_projection (hp : 1<p) : Virtual d m p := by
  induction d with
  | zero => exact zero_virtual m hp
  | succ d ih => exact virtual_step hp ih

end JointEntropy.Grid.Site
