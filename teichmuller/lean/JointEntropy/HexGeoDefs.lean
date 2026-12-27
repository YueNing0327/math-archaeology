import JointEntropy.HexEvalDefs

noncomputable section
namespace JointEntropy.Hex.Eval
open Real Set

def Face (a k : ℝ) : Prop :=
  (a = 0 ∧ k = 0) ∨ (a=M ∧ k=0.52) ∨ (a=M-0.067 ∧ k=0.38)

def facet (a k u y : ℝ) :=
  (1+0.157+u)*M-y-exp (-y)*(1+exp (-y)*(0.157+u))*(a-k*shift y u)

def plot (positive : Bool) (n R m u y t : ℝ) :=
  if positive then pos n R m u y else neg n R u y t

def patch (positive : Bool) (a k n R m u y t : ℝ) :=
  let T := shift y u
  let shared := (1+0.157+u)*M+u+n*facet a k u y-R*(log u+u)
  if positive then shared-(1-R+m)*(u+y)-C m-n*J m T
  else shared+(R-1)*t-(1+n)*sixNegative t-n*sixP sixNegative (T-t)

def Chord (c l r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc l r, f x ≤ max (f l) (f r)+c*(r-l)^2/8

def bendT (positive : Bool) (n : ℝ) :=
  if positive then 0 else (1+n)*0.52+n*F

def toll (positive : Bool) (n du dy dt : ℝ) :=
  (n*F*du^2+18*n*dy^2+bendT positive n*dt^2)/8

end JointEntropy.Hex.Eval
