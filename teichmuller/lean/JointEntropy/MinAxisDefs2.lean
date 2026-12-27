import JointEntropy.MinAxisDefs

/-! Only the region z < min (1,y) is used on this cross-section. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace JointEntropy.Grid.MinAxis
open JointEntropy.Cross Quart Ramp
variable {m : ℕ}

def goodTop (x : ℝ) (I : Rows m) :=
  sSup (insert 0 (Set.range (fun i => if bad (I i) then 0 else nlen x (I i))))
def budget (x : ℝ) (I : Rows m) := nlen x (poor I)
def aid (b z : ℝ) := if b ≤ 0.71 then rebate b z else max 0 (b-z)
def escrow (z : ℝ) := if 1 ≤ z then z-0.71 else 0
def gift (y : ℝ) := if y < 1 then 1-0.71*y else 0
def low (s : ℝ) := if s ≤ 1 then Cross.Q s else 0
def fuel (b h : ℝ) (U : Set ℝ) (y : ℝ) :=
  let s := volume.real U
  if y < h ∧ y < 1 then
    if y ∈ U then low s else γ-gap b y
  else if h < 1 ∧ h < y ∧ y ∈ U then allowance b s (volume.real (U ∩ Ioi 1)) U y else 0
def credit (x : ℝ) (I : Rows m) (i : Fin m) (y : ℝ) :=
  if bad (I i) ∧ budget x I ≤ 0.71 then
    fuel (budget x I) (goodTop x I) (stretch x (I i)) y
  else 0
def visible (x : ℝ) (i : Fin m) (y : ℝ) :=
  volume.real (tile x i ∩ Ioo 0 (min 1 y))

def creditSum (x : ℝ) (I : Rows m) (y : ℝ) :=
  ∑ i, visible x i y * credit x I i y

def finance (x : ℝ) (I : Rows m) (j i : Fin m) (y : ℝ) (v : ℝ) :=
  if j ∈ I i then visible x i y * v else 0

def debit (x : ℝ) (I J : Rows m) (j : Fin m) (y : ℝ) (R : Fin m → ℝ) :=
  (if bad (J j) then gift y else 0) + ∑ i, finance x I j i y (R i)

structure backing (x : ℝ) (I J : Rows m) (j : Fin m) (y : ℝ) (R : Fin m → ℝ) : Prop where
  opposite : ∀ i l, l ∈ I i ↔ i ∈ J l
  nonneg : ∀ i, j ∈ I i → 0 ≤ R i
  reached : ∀ i, j ∈ I i → low (nlen x (I i)) +
    (1/nlen x (J j)-1/nlen x (deck I)) ≤ R i
  remote : ∀ i, j ∈ I i → nlen x (J j) ≤ budget x I → budget x I ≤ 0.71 →
    allowance (budget x I) (nlen x (I i)) (volume.real (stretch x (I i) ∩ Ioi 1))
      (stretch x (I i)) y ≤ R i

end JointEntropy.Grid.MinAxis
