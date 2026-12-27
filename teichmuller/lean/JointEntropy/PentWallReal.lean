import JointEntropy.PentWallDual
import JointEntropy.PentWallIncoming
noncomputable section
open Set MeasureTheory Function
open scoped Classical
namespace JointEntropy.Grid.PentWall
open Ramp Site
open Teichmuller Five
variable {d m : ℕ} {p v : ℝ} {a : Table (d+2)}
private theorem gated_average (x : Cell d m) {f g w : Pt d → ℝ} {c v b : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hw : Continuous w)
    (P Q : Prop) [Decidable P] [Decidable Q]
    (h : ∀ y, c * ((if P then f y else 0) + v*(if Q then g y else 0) + b) ≤ w y) :
    c * ((if P then avg x f else 0) + v*(if Q then avg x g else 0) + b) ≤ avg x w := by
  have hi {f : Pt d → ℝ} (hf : Continuous f) :
      Integrable (fun u => f (point x u)) (volume.restrict (unit d)) :=
    unit_integrable (hf.comp (show Continuous (point x) by unfold point; fun_prop))
  have hif : Integrable (fun u => if P then f (point x u) else 0) (volume.restrict (unit d)) := by
    by_cases he : P
    · simpa only [he, ite_true] using hi hf
    · simp [he]
  have hig : Integrable (fun u => if Q then g (point x u) else 0) (volume.restrict (unit d)) := by
    by_cases he : Q
    · simpa only [he, ite_true] using hi hg
    · simp [he]
  have hb : Integrable (fun _ => b) (volume.restrict (unit d)) := unit_integrable continuous_const
  have H := integral_mono (((hif.add (hig.const_mul v)).add hb).const_mul c) (hi hw) (fun u => h (point x u))
  rw [integral_const_mul, integral_add' (hif.add (hig.const_mul v)) hb,integral_add' hif (hig.const_mul v),
    integral_const_mul,setIntegral_const,measureReal_def,unit_volume,ENNReal.toReal_one,one_smul] at H
  by_cases hP : P <;> by_cases hQ : Q <;> simpa [hP, hQ, avg] using H
private theorem seat_average [NeZero m] (ha : Positive a) (hp : 1 < p) (hv : v ∈ Icc (0:ℝ) 1)
    (k : Fin (d+2)) (i : Fin (d+1)) (S : Set (Fin m)) (x : Cell d m) :
    let fee := fun A y => tab p (core a k i) A ((crossIndex k i).insertNth 1 y) 1
    selfScale a k i p * ((if 0 < volume.real (strip S) then avg x (fee S) else 0) +
      v*(if 0 < height 0.173 (strip S) then avg x (fee ∅) else 0) + dualGain (gamma p) v * left S) ≤
        avg x (fun y => fence S (fun t => tangentFee a p k i (i.insertNth t y))) := by
  intro fee
  have ht (B : Set (Fin m)) : Continuous (fee B) := by
    have hy : Continuous (fun y : Pt d => ((1:ℝ), ((crossIndex k i).insertNth 1 y : Pt (d+1)))) :=
      continuous_const.prodMk (continuous_const.finInsertNth (crossIndex k i) continuous_id')
    simpa only [Function.comp_def, Function.uncurry_apply_pair, fee] using
      (tab_joint_cont hp (core a k i) B).comp hy
  have hw : Continuous (fun y : Pt d => fence S (fun t => tangentFee a p k i (i.insertNth t y))) := by
    unfold fence
    refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
    exact (tangentFee_continuous a hp.le k i).comp (continuous_const.finInsertNth i continuous_id')
  refine gated_average x (ht S) (ht ∅) hw (0 < volume.real (strip S)) (0 < height 0.173 (strip S))
    ?_
  intro y
  have ht := row_point hp hv (show 0 ≤ core a k i from relative_nonneg ha _)
    ((crossIndex k i).insertNth 1 y) S
  refine (mul_le_mul_of_nonneg_left ht (show 0 ≤ selfScale a k i p from Real.rpow_nonneg (ha _ _).le _)).trans_eq ?_
  rw [fence,fence,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tangent_normalize ha p k i (show 0 ≤ edgeTop j by unfold edgeTop; positivity),mul_assoc]
private theorem seat_sum (p : ℝ) (c : Pt (d+1)) (k : Fin (d+1))
    (D : Set (Cell d m)) (f : Fibres d m) :
    seatsPay p c k D f =
      ∑ x, if x ∈ D then avg x (fun y => tab p c (f x) (k.insertNth 1 y) 1) else 0 := by
  rw [seatsPay, ← weightSum_eq]
  simp only [weightSum, Set.indicator_apply]
def first (a : Table (d+2)) (p : ℝ) (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :=
  selfScale a k i p * seatsPay p (core a k i) (crossIndex k i) (foot A i) (slices A i)
def Z (a : Table (d+2)) (p : ℝ) (k : Fin (d+2)) (i : Fin (d+1)) (E : Set (Cell d m)) :=
  selfScale a k i p * seatsPay p (core a k i) (crossIndex k i) E (blank d m)
def second (A : Set (Cell (d+1) m)) (i : Fin (d+1)) := badBase (tracks A i)
def cost (a : Table (d+2)) (p : ℝ) (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :=
  (m:ℝ)^d * gridCost (tangentFee a p k i) i A
theorem real_span [NeZero d] [NeZero m] (ha : Positive a) (hp : 1 < p) (hv : v ∈ Icc (0:ℝ) 1)
    (k : Fin (d+2)) (i : Fin (d+1)) (A : Set (Cell (d+1) m)) :
    first a p k i A + v*Z a p k i (second A i) +
      selfScale a k i p * dualGain (gamma p) v * spanSum A i ≤ cost a p k i A := by
  rw [first,Z,cost,spanSum,gridCost_fence _ (tangentFee_continuous a hp.le k i),seat_sum,seat_sum]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [foot,rowLength,tracks,second,badBase,secondHt,blank,mem_ofPred_eq]
  refine le_trans (le_of_eq ?_) (seat_average ha hp hv k i (slices A i x) x)
  rw [mul_add,mul_add,mul_left_comm v,← mul_assoc _ (dualGain _ _)]
  rfl
theorem real [NeZero d] [NeZero m] (ha : Positive a) (hp : 1 < p) (hv : v ∈ Icc (0:ℝ) 1)
    (k : Fin (d+2)) (i r : Fin (d+1)) (j : Fin d) (hr : r.succAbove j = i) (A : Set (Cell (d+1) m)) :
    first a p k i A + v*Z a p k i (second A i) +
      selfScale a k i p / gamma p * dualGain (gamma p) v * PentProjection.angular p A r j ≤ cost a p k i A := by
  have hg := gamma_pos hp
  have he := incoming hp A r j
  rw [hr] at he
  have hs : 0 ≤ selfScale a k i p := Real.rpow_nonneg (ha _ _).le _
  have ht := mul_le_mul_of_nonneg_left he (mul_nonneg (div_nonneg hs hg.le) (dualGain_nonneg (gamma_mem hp) hv))
  refine (add_le_add le_rfl ht).trans ?_
  rw [show selfScale a k i p/gamma p*dualGain (gamma p) v*(gamma p*spanSum A i) =
      selfScale a k i p*dualGain (gamma p) v*spanSum A i by field_simp]
  exact real_span ha hp hv k i A
end JointEntropy.Grid.PentWall
