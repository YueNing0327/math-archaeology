/-
SPDX-License-Identifier: Apache-2.0
A bijection of labels with bit strings under which the prescribed marginal
is exactly a product of positive binary laws.
-/
import Rigidity

open Finset Function
noncomputable section
namespace CubeTest

def Law.push {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (p : Law A) (f : A → B) (onto : Surjective f) : Law B where
  w b := p.E (fun a => if b = f a then 1 else 0)
  pos b := by
    obtain ⟨a,ha⟩ := onto b
    apply Law.positive
    · intro u; split <;> norm_num
    · exact ⟨a, by simp [ha]⟩
  total := by
    rw [← Law.sum p (fun b a => if b = f a then 1 else 0)]
    simp [Law.const]

namespace Replacement
variable {J : Type} [Fintype J] [DecidableEq J]
  {I : Type} [DecidableEq I] [Fintype I]
  {X Y : J → Type} [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  (R : Replacement I X Y)

def marginal (i : I) : ℝ := ∏ j, (R.old j).E fun b => bit i (R.B j b)

structure Reading where
  code : I ≃ (J → Bool)
  test : ∀ j, Y j → Bool
  onto : ∀ j, Surjective (test j)
  reads : ∀ j b i, i ∈ R.B j b ↔ code i j = test j b

variable {R}

theorem Coding.reading (C : R.Coding) (m : R.Matched)
    (one : R.Once) (two : R.Twice) (allOld : R.Original) :
    Nonempty R.Reading := by
  let base := fun j => (R.old j).available.some
  let X₀ := fun j => R.B j (base j)
  let f := fun (i : I) j => decide (i ∈ X₀ j)
  let g := fun j (b : Y j) => decide (R.B j b = X₀ j)
  have onto (j : J) : Surjective (g j) := by
    intro v
    cases v
    · obtain ⟨b,hb⟩ := C.complementary m one two j (base j)
      obtain ⟨i,⟨hi,_⟩,_⟩ := C.old_one one j (base j) (fun _ => false)
      have nh : R.B j b ≠ X₀ j := by
        intro h
        have q : i ∈ R.B j b := h.symm ▸ hi
        rw [hb, mem_compl] at q
        exact q hi
      exact ⟨b, by simp [g,nh]⟩
    · exact ⟨base j, by simp [g,X₀]⟩
  have reads (j : J) (b : Y j) (i : I) : i ∈ R.B j b ↔ f i j = g j b := by
    by_cases h : R.B j b = X₀ j
    · simp [f,g,h]
    · have d := Coding.dichotomy m one (C.old_selector one two j (base j))
        (C.old_selector one two j b)
      have e : R.B j b = (X₀ j)ᶜ := d.resolve_left h
      simp only [f,g,decide_eq_false h]
      simp [e]
  have matchAll (w : J → Bool) : ∃! i, f i = w := by
    choose b hb using fun j => onto j (w j)
    have hh (i : I) : (∀ j, i ∈ R.B j (b j)) ↔ f i = w := by
      simp only [reads, hb]
      exact funext_iff.symm
    obtain ⟨i,hi,u⟩ := allOld b
    exact ⟨i,(hh i).mp hi,fun r hr => u r ((hh r).mpr hr)⟩
  have bij : Bijective f := ⟨fun i u h => (matchAll (f u)).unique h rfl,
    fun w => (matchAll w).exists⟩
  exact ⟨⟨Equiv.ofBijective f bij,g,onto,reads⟩⟩

omit [Fintype I] in
theorem Reading.factorization (D : R.Reading) :
    ∃ W : J → Law Bool, ∀ i, R.marginal i = (joint W).w (D.code i) := by
  let W := fun j => (R.old j).push (D.test j) (D.onto j)
  refine ⟨W, fun i => ?_⟩
  change _ = ∏ j, (W j).w (D.code i j)
  unfold marginal
  refine prod_congr rfl fun j _ => ?_
  simp only [W,Law.push,bit,D.reads]

/-- Formula (5), from the mixed-corner condition on actual sampled sets.
The output probabilities p are fixed, not chosen by the construction. -/
theorem binary_marginal [Nonempty J] (p : I → ℝ) (pm : ∀ i, p i = R.marginal i)
    (m : R.Matched) (full : R.Proper) (bad : R.Fails)
    (n : Fintype.card I = 2 ^ Fintype.card J) :
    ∃ (f : I ≃ (J → Bool)) (W : J → Law Bool),
      ∀ i, p i = ∏ j, (W j).w (f i j) := by
  have t : R.Tight := ⟨m,full.once,bad,n⟩
  obtain ⟨C⟩ := t.coding
  obtain ⟨D⟩ := C.reading m full.once full.twice full.original
  obtain ⟨W,h⟩ := D.factorization
  exact ⟨D.code,W,fun i => (pm i).trans (h i)⟩

end Replacement
end CubeTest
