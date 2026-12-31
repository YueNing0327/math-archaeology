/-
SPDX-License-Identifier: Apache-2.0
A proof rule for finite conic certificates. Coordinate zero holds the scale.
-/
import Asymptotic
import Conjectures.AiFoundations.ReluConeActive
import Conjectures.AiFoundations.ReluConeInactive

noncomputable section
namespace Homogeneous
open Finset
variable {n m p q : ℕ}

def tail (x : Vec (n+1)) : Vec n := fun i => x i.succ

def form (w : Vec n) (a : ℝ) : Vec (n+1) →ₗ[ℝ] ℝ where
  toFun x := dot w (tail x) + a*x 0
  map_add' x y := by
    simp only [dot,tail,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' t x := by
    simp only [dot,tail,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_add,mul_sum]
    congr 1
    · exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    · ring

def stable (F : Vec n →ₗ[ℝ] ℝ) (r : Fin m → Vec n) :=
    (∀ i, 0 ≤ F (r i)) ∨ (∀ i, F (r i) ≤ 0)

theorem relu_sum (F : Vec n →ₗ[ℝ] ℝ) (r : Fin m → Vec n)
    (h : stable F r) (t : Vec m) (ht : ∀ i, 0 ≤ t i) :
    max 0 (F (∑ i, t i • r i)) = ∑ i, t i * max 0 (F (r i)) := by
  rcases h with h|h
  · rw [Conjectures.AiFoundations.ReluConeActive n m F r h t ht]
    exact sum_congr rfl fun i _ => by rw [max_eq_right (h i)]
  · rw [Conjectures.AiFoundations.ReluConeInactive n m F r h t ht]
    symm
    exact sum_eq_zero fun i _ => by rw [max_eq_left (h i),mul_zero]

def layer (W : Fin p → Vec n) (a : Vec p) (x : Vec (n+1)) : Vec (p+1) :=
    Fin.cons (x 0) (fun i => max 0 (form (W i) (a i) x))

theorem layer_sum (W : Fin p → Vec n) (a : Vec p) (r : Fin m → Vec (n+1))
    (h : ∀ j, stable (form (W j) (a j)) r) (t : Vec m) (ht : ∀ i, 0 ≤ t i) :
    layer W a (∑ i, t i • r i) = ∑ i, t i • layer W a (r i) := by
  funext j
  refine Fin.cases ?_ (fun u => ?_) j
  · simp only [layer,Fin.cons_zero,Finset.sum_apply,Pi.smul_apply]
  · simp only [layer,Fin.cons_succ,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact relu_sum _ _ (h u) _ ht

def Net.lift (f : Net n p q) (x : Vec (n+1)) :=
    form f.v f.c (layer f.U f.b (layer f.W f.a x))

lemma lift_slice (f : Net n p q) (x : Vec n) :
    f.lift (Fin.cons 1 x) = f.run x := by
  simp [Net.lift,layer,form,tail,dot,Net.run,activate]

lemma lift_far (f : Net n p q) (x : Vec n) :
    f.lift (Fin.cons 0 x) = f.main x := by
  simp [Net.lift,layer,form,tail,dot,Net.main,Net.zeroed,Net.run,activate]

structure Cell (f : Net n p q) (r : Fin m → Vec (n+1)) (j : Fin n) : Prop where
  inner : ∀ k, stable (form (f.W k) (f.a k)) r
  outer : ∀ u, stable (form (f.U u) (f.b u)) (fun i => layer f.W f.a (r i))
  best : ∀ i, Wins (tail (r i)) j

variable {f : Net n p q} {r : Fin m → Vec (n+1)} {j : Fin n}
lemma Cell.lift_sum (cell : Cell f r j) (t : Vec m) (ht : ∀ i, 0 ≤ t i) :
    f.lift (∑ i, t i • r i) = ∑ i, t i * f.lift (r i) := by
  unfold Net.lift
  rw [layer_sum _ _ _ cell.inner t ht,layer_sum _ _ _ cell.outer t ht]
  simp only [map_sum,map_smul,smul_eq_mul]

lemma Cell.best_sum (cell : Cell f r j) (t : Vec m) (ht : ∀ i, 0 ≤ t i) :
    Wins (tail (∑ i, t i • r i)) j := by
  intro u
  simp only [tail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cell.best i u) (ht i)

/-- A single bound works on a cone even if some generators are at infinity.
    The right hand side may depend linearly on the homogenized coordinates. -/
theorem Cell.envelope (cell : Cell f r j) (t : Vec m) (ht : ∀ i, 0 ≤ t i)
    (g : Vec (n+1) →ₗ[ℝ] ℝ)
    (bound : ∀ i, |f.lift (r i) - tail (r i) j| ≤ g (r i)) :
    |f.lift (∑ i, t i • r i) - tail (∑ i, t i • r i) j| ≤ g (∑ i, t i • r i) := by
  rw [cell.lift_sum t ht]
  simp only [tail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_smul]
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (ht i)]
  exact mul_le_mul_of_nonneg_left (bound i) (ht i)

/-- Finite cells for a set of inputs in one slice (height zero or one). -/
structure Fan (f : Net n p q) (Ω : Set (Vec n)) (z : ℝ) where
  size : ℕ
  arity : Fin size → ℕ
  rays : ∀ k, Fin (arity k) → Vec (n+1)
  best : Fin size → Fin n
  cells : ∀ k, Cell f (rays k) (best k)
  cover : ∀ x ∈ Ω, ∃ (k : Fin size) (t : Vec (arity k)), (∀ i, 0 ≤ t i) ∧
    (∑ i, t i • rays k i) = Fin.cons z x

theorem Fan.envelope {Ω : Set (Vec n)} {z : ℝ} (F : Fan f Ω z)
    (g : Vec (n+1) →ₗ[ℝ] ℝ)
    (bound : ∀ k i, |f.lift (F.rays k i) - tail (F.rays k i) (F.best k)| ≤ g (F.rays k i))
    (x : Vec n) (hx : x ∈ Ω) : ∃ j, Wins x j ∧
    |f.lift (Fin.cons z x) - x j| ≤ g (Fin.cons z x) := by
  obtain ⟨k,t,ht,eq⟩ := F.cover x hx
  have b := (F.cells k).best_sum t ht
  have u := (F.cells k).envelope t ht g (bound k)
  rw [eq] at b u
  have h : tail (Fin.cons z x) = x := by funext i; simp [tail]
  rw [h] at b u
  exact ⟨_,b,u⟩

/-- At height 1 generators yield a global fit on the covered set. -/
theorem Fan.fit {Ω : Set (Vec n)} (F : Fan f Ω 1) (E : ℝ)
    (bound : ∀ k i, |f.lift (F.rays k i) - tail (F.rays k i) (F.best k)| ≤ E * F.rays k i 0)
    (x : Vec n) (hx : x ∈ Ω) (u : Fin n) (hu : Wins x u) :
    |f.run x - x u| ≤ E := by
  obtain ⟨j,hj,h⟩ := F.envelope (form 0 E)
    (by simpa only [form,LinearMap.coe_mk,AddHom.coe_mk,dot,Pi.zero_apply,zero_mul,
      sum_const_zero,zero_add] using bound) x hx
  have hj' := le_antisymm (hu j) (hj u)
  rw [lift_slice,hj'] at h
  simpa [form,dot] using h

/-- At infinity a certificate for only the sorted sector suffices when the
    zero-bias function is symmetric; the actual biased network need not be. -/
theorem Fan.sorted_width (F : Fan f {x | Monotone x} 0)
    (hn : 0 < n) (perm : ∀ x, ∀ σ : Equiv.Perm (Fin n), f.main (x ∘ σ) = f.main x)
    (bound : ∀ k i, f.lift (F.rays k i) = tail (F.rays k i) (F.best k)) :
    WidthChecks n p q ∧ Fits f.run f.cost := by
  apply Homogeneous.sorted_width f hn perm
  intro x hx
  obtain ⟨j,hj,h⟩ := F.envelope 0
    (by intro k i; simp [bound]) x hx
  rw [lift_far] at h
  have he : f.main x = x j := sub_eq_zero.mp (abs_nonpos_iff.mp h)
  intro i hi ε hε R
  have same := he.trans (le_antisymm (hi j) (hj i))
  let t := max (max R 0) (f.cost/ε)+1
  have hr : R < t := lt_add_of_le_of_pos ((le_max_left R 0).trans (le_max_left _ _)) zero_lt_one
  have ht : 0 < t := lt_add_of_le_of_pos ((le_max_right R 0).trans (le_max_left _ _)) zero_lt_one
  have step : f.cost/ε < t := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  refine ⟨t,hr,ht,le_trans ?_ ((div_lt_iff₀ hε).mp step).le⟩
  have ev := perturbation f (t • x)
  rwa [main_scale f x ht.le,same] at ev

end Homogeneous
