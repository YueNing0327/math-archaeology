import JointEntropy.CompDefs

noncomputable section
open Set
namespace JointEntropy.Comp

def ratio (l d b t : ℝ) := (d+b*t)/(l+t)
def axis (l d b t : ℝ) := tag (l+t) (d+b*t)
def flow (l d b : ℝ) (f g : ℝ → ℝ) (t : ℝ) :=
  bill (l+t) (d+b*t) (fun z => f z + t*g z)

def model (l d a b m t : ℝ) :=
  let u := ratio l d b t
  let R := axis l d b t
  R + (1+u-a)*(1+l/(l+t)*(m-0.153*(R-tag l d))) + edge a u

def margin (l d a : ℝ) (f g : ℝ → ℝ) :=
  g (tag l d) + (1+d/l-a)*(derivWithin f (Ioi (tag l d)) (tag l d)/l) + edge a (d/l)

end JointEntropy.Comp

