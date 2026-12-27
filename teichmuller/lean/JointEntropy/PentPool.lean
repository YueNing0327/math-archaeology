import JointEntropy.GridNormalScore
import Mathlib.Data.Nat.Factorial.Basic

/-! Exact threshold pooling for binary lines. A common factorial mesh
contains every tie. No floating-point comparison or sampling is used. -/
noncomputable section
open Finset Set
open scoped Classical
namespace JointEntropy.Grid.Pool
variable {m : ℕ} {A B S T : Set (Fin m)}

def bit (A : Set (Fin m)) (x : Fin m) : ℝ := if x ∈ A then 1 else 0
def reward (A S : Set (Fin m)) (t : ℝ) := ∑ i, bit S i * (bit A i - t)
def Best (A S : Set (Fin m)) (t : ℝ) := IsUpperSet S ∧
  ∀ T, IsUpperSet T → reward A T t ≤ reward A S t

theorem exists_best (A : Set (Fin m)) (t : ℝ) : ∃ S, Best A S t := by
  obtain ⟨S,hs,h⟩ := Set.exists_max_image {S | IsUpperSet S} (fun S => reward A S t)
    (Set.toFinite _) ⟨∅,isUpperSet_empty⟩
  exact ⟨S,hs,h⟩

theorem nested {t u : ℝ} (hs : Best A S t) (ht : Best B T u) (hab : A ⊆ B) (hu : u < t) :
    S ⊆ T := by
  by_contra h
  obtain ⟨i,hi,hi'⟩ := Set.not_subset.mp h
  have H := add_le_add (hs.2 (S ∩ T) (hs.1.inter ht.1)) (ht.2 (S ∪ T) (hs.1.union ht.1))
  unfold reward at H
  rw [← sum_add_distrib,← sum_add_distrib] at H
  apply H.not_gt
  refine sum_lt_sum (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · have hb : bit A j ≤ bit B j := by unfold bit; split_ifs <;> norm_num; exact absurd (hab ‹_›) ‹_›
    by_cases h₁ : j ∈ S <;> by_cases h₂ : j ∈ T <;>
      simp [bit,h₁,h₂] at hb ⊢; linarith
  · have hb : bit A i ≤ bit B i := by unfold bit; split_ifs <;> norm_num; exact absurd (hab ‹_›) ‹_›
    simp [bit,hi,hi'] at hb ⊢
    linarith

def mesh (m : ℕ) : ℝ := (Nat.factorial m : ℝ)
theorem mesh_pos (m : ℕ) : 0 < mesh m := Nat.cast_pos.mpr (Nat.factorial_pos m)

def level (m k : ℕ) : ℝ := (k:ℝ) / mesh m
def layer (A : Set (Fin m)) (k : ℕ) :=
  (exists_best A ((level m k + level m (k+1))/2)).choose

theorem layer_best (A : Set (Fin m)) (k : ℕ) :
    Best A (layer A k) ((level m k + level m (k+1))/2) := (exists_best A _).choose_spec

theorem level_lt (m k : ℕ) : level m k < level m (k+1) :=
  (div_lt_div_iff_of_pos_right (mesh_pos m)).mpr (by simp)

private theorem counts (A S : Set (Fin m)) (t : ℝ) :
    reward A S t = ((S ∩ A).ncard:ℝ) - S.ncard*t := by
  have e (T : Set (Fin m)) : ∑ i, bit T i = (T.ncard:ℝ) := by
    simp [bit,Finset.sum_boole]
    rw [show Finset.univ.filter (fun x => x ∈ T) = T.toFinset by ext; simp, Set.toFinset_card]
    rw [Set.ncard, Set.encard_eq_coe_toFinset_card, ENat.toNat_natCast, Set.toFinset_card]
  have h (i) : bit S i * bit A i = bit (S ∩ A) i := by
    by_cases h : i ∈ S <;> simp [bit,h]
  simp_rw [reward,mul_sub,h,sum_sub_distrib,← sum_mul,e]



private theorem no_cross (k : ℕ) (hle : T ⊆ S)
    (h₀ : reward A T (level m k) ≤ reward A S (level m k))
    (h₁ : reward A S (level m (k+1)) ≤ reward A T (level m (k+1))) :
    reward A T (level m k) = reward A S (level m k) ∨
    reward A S (level m (k+1)) = reward A T (level m (k+1)) := by
  by_cases eq : T = S
  · exact Or.inl (by rw [eq])
  have hl := Set.ncard_lt_ncard (show T ⊂ S from ⟨hle,fun h => eq (Subset.antisymm hle h)⟩)
  have hb : S.ncard ≤ m := by simpa using Set.ncard_le_card S
  obtain ⟨a,ha⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hl) (show S.ncard-T.ncard ≤ m by omega)
  have hd : mesh m = ((S.ncard:ℝ)-T.ncard)*a := by
    rw [mesh,ha,Nat.cast_mul,Nat.cast_sub hl.le]
  have hd₀ : 0 < (S.ncard:ℝ)-T.ncard := sub_pos.mpr (by exact_mod_cast hl)
  by_contra! h
  have l := h₀.lt_of_ne h.1
  have r := h₁.lt_of_ne h.2
  simp only [counts,level,Nat.cast_add,Nat.cast_one] at l r
  have hm := mesh_pos m
  field_simp at l r
  rw [hd] at l r
  have x : (T ∩ A).ncard * a + k < (S ∩ A).ncard * a := by
    suffices h : ((T ∩ A).ncard:ℝ)*a + k < ((S ∩ A).ncard:ℝ)*a by exact_mod_cast h
    apply lt_of_mul_lt_mul_left _ hd₀.le
    linarith only [l]
  have y : (S ∩ A).ncard * a < (T ∩ A).ncard * a + (k+1) := by
    suffices h : ((S ∩ A).ncard:ℝ)*a < ((T ∩ A).ncard:ℝ)*a + (k+1) by exact_mod_cast h
    apply lt_of_mul_lt_mul_left _ hd₀.le
    linarith only [r]
  omega

theorem endpoints (A : Set (Fin m)) (k : ℕ) :
    Best A (layer A k) (level m k) ∧ Best A (layer A k) (level m (k+1)) := by
  have h := layer_best A k
  have ht := level_lt m k
  have avg (S : Set (Fin m)) : reward A S ((level m k + level m (k+1))/2) =
      (reward A S (level m k) + reward A S (level m (k+1)))/2 := by
    simp only [counts]; ring
  constructor
  · obtain ⟨S,s⟩ := exists_best A (level m k)
    have g := h.2 S s.1
    rw [avg,avg] at g
    have a := s.2 _ h.1
    have b : reward A S (level m (k+1)) ≤ reward A (layer A k) (level m (k+1)) := by linarith
    have c := no_cross k (nested h s Subset.rfl (by linarith)) a b
    exact ⟨h.1,fun T ht => (s.2 _ ht).trans (by rcases c with c|c <;> linarith)⟩
  · obtain ⟨S,s⟩ := exists_best A (level m (k+1))
    have g := h.2 S s.1
    rw [avg,avg] at g
    have b := s.2 _ h.1
    have a : reward A S (level m k) ≤ reward A (layer A k) (level m k) := by linarith
    have c := no_cross k (nested s h Subset.rfl (by linarith)) a b
    exact ⟨h.1,fun T ht => (s.2 _ ht).trans (by rcases c with c|c <;> linarith)⟩


theorem anti (A : Set (Fin m)) : Antitone (layer A) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl|h
  · exact le_rfl
  apply nested (layer_best A _) (layer_best A _) Subset.rfl
  have h₁ := level_lt m i
  have h₂ := level_lt m j
  have h₃ : level m (i+1) ≤ level m j :=
    (div_le_div_iff_of_pos_right (mesh_pos m)).mpr (by exact_mod_cast h)
  linarith

theorem mono (k : ℕ) (hab : A ⊆ B) : layer A k ⊆ layer B k :=
  nested (endpoints A k).2 (endpoints B k).1 hab (level_lt m k)

def size (A : Set (Fin m)) := (A.ncard:ℝ)
def potential (A : Set (Fin m)) (k : ℕ) := mesh m * reward A (layer A k) (level m k)

theorem step (A : Set (Fin m)) (k : ℕ) :
    size (layer A k) = potential A k - potential A (k+1) := by
  have h := (endpoints A k).2
  have g := (endpoints A (k+1)).1
  have he := le_antisymm (h.2 _ g.1) (g.2 _ h.1)
  rw [potential,potential,he,counts,counts,level,level,size,Nat.cast_add,Nat.cast_one]
  have hm := mesh_pos m
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem finish (A : Set (Fin m)) : potential A (Nat.factorial m) = 0 := by
  have h := (endpoints A (Nat.factorial m)).1.2 ∅ isUpperSet_empty
  have he : level m (Nat.factorial m) = 1 := div_self (mesh_pos m).ne'
  simp only [he,counts,empty_inter,ncard_empty,Nat.cast_zero,mul_one,zero_sub,neg_zero] at h
  rw [potential,he,counts,mul_one,sub_eq_zero.mpr (le_antisymm
    (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left)) (sub_nonneg.mp h)),mul_zero]

theorem start (A : Set (Fin m)) : potential A 0 = mesh m * size A := by
  have h := (endpoints A 0).1.2 Set.univ isUpperSet_univ
  simp [counts,level] at h
  rw [potential,counts,size]
  simp [level,le_antisymm (Set.ncard_le_ncard (inter_subset_right : layer A 0 ∩ A ⊆ A)) h]

theorem mass (A : Set (Fin m)) :
    ∑ k ∈ Finset.range (Nat.factorial m), size (layer A k) = mesh m * size A := by
  simp_rw [step]
  rw [Finset.sum_range_sub',start,finish,sub_zero]

end JointEntropy.Grid.Pool
