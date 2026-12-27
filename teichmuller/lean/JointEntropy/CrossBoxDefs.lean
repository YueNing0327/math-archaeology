import JointEntropy.CrossDefs

namespace JointEntropy.Cross
noncomputable section
open Set Real

def lineC (l u v h e y : ℝ) :=
  (1-u)*h+(3-u)*y-max 0 (u-y)*floorU v+e*(l*(v-1)+h)
def lineR (j l v h e x : ℝ) :=
  0.85+x/v+j*(h+0.30-upper v+l*x-e*l)
def chord (j l r v h : ℝ) :=
  max 0 (v+j*r+h/l-1)/4

def BoxOk (j l B R u v x y : ℝ) : Prop :=
  ∀ b ∈ Icc B R, ∀ e : ℝ, e=0 ∨ e=chord j l R v (topH l y) →
    lineC l u v (topH l y) e y ≤ x/b+lineR j l v (floorH l x) e x*b

def Checked (j l B R : ℝ) : Prop :=
  ∀ {s a : ℝ}, s ∈ Icc (1/64:ℝ) 1 → a ∈ Icc 0 s →
    ∃ u v x y, s ∈ Icc u v ∧ a ∈ Icc x y ∧ u ∈ Icc 0 1 ∧ v ≤ 1 ∧
      0 ≤ x ∧ y ≤ 1 ∧ BoxOk j l B R u v x y

end
end JointEntropy.Cross
