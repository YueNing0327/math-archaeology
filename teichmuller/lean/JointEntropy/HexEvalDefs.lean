import JointEntropy.HexWindows

/-! Unrounded expressions for the finite small-height interval. -/
noncomputable section
namespace JointEntropy.Hex.Eval
open Real Set

def M : ℝ := 1.0472
def F : ℝ := 2.0472
def C (m : ℝ) := (1+m)*log (1+m)-m
def J (m T : ℝ) := m*T+(1-m/M)*positivePrice F T
def pos (n R m u y : ℝ) :=
  let T := shift y u
  (1+0.157+u)*M+u+n*sixD u y T-R*(log u+u) -
    (1-R+m)*(u+y)-C m-n*J m T
def neg (n R u y t : ℝ) :=
  let T := shift y u
  (1+0.157+u)*M+u+n*sixD u y T+(R-1)*t-(1+n)*sixNegative t-
    n*sixP sixNegative (T-t)-R*(log u+u)

def dualFee (N R : ℝ) :=
  if R ≤ 0.157*N then R*log 0.157 else 0.157*N+R*(log (R/N)-1)
def label (j k K g w : ℝ) :=
  (j*g*k+w)*log ((j*g*k+w)/(g*K))-j*g*k*log j-w
def B (k K g w : ℝ) := max (label 1 k K g w) (label F k K g w)
def E (w ν : ℝ) := w*(log (w/ν)-1)
def bill (k K g ξ : ℝ) :=
  g*k*(1+ξ+positivePrice F ξ)-g*K*exp ξ

def duel (low : Bool) (k K g D R v q : ℝ) :=
  if low then B k K g (v+R)-8.69*g+R*log 0.015
  else B k K g (v-q) + E (q+R) (D*K)

def charge (positive : Bool) (n m u y t : ℝ) :=
  let T := shift y u
  let shared := (1+0.157+u)*M+u+n*sixD u y T
  if positive then shared+(1+m)*(-t)-C m-n*J m T
  else shared-t-(1+n)*sixNegative t-n*sixP sixNegative (T-t)

structure Scene where
  positive : Bool
  b : ℝ
  u : ℝ
  y : ℝ
  ℓ : ℝ
  ξ : ℝ
  hb : b ∈ Ioc (0:ℝ) 1
  hu : u ∈ Icc 0 (log 2)
  hy : 0 ≤ y
  hℓ : ℓ ∈ Ioc (0:ℝ) 1
  hyℓ : y ≤ -log ℓ
  sign : if positive then -log ℓ+u-ξ ≤ 0 else 0 ≤ -log ℓ+u-ξ

def Scene.t (s : Scene) := -log s.ℓ+s.u-s.ξ
def Scene.Q (s : Scene) := max 0 (s.ℓ*s.u/s.b-0.157)
def Scene.low (s : Scene) : Bool := decide (Cb s.b ≠ -2*log s.b)
def Scene.v (s : Scene) (m R : ℝ) := if s.positive then 1-R+m else 0
def Scene.geometry (s : Scene) (n R m : ℝ) :=
  if s.positive then pos n R m s.u s.y else neg n R s.u s.y s.t

def raw (s : Scene) (g D S k K W n m : ℝ) :=
  2+0.157+F*W-S+charge s.positive n m s.u s.y s.t-(1+n)*g*s.Q+
    g*k*(1+s.ξ+positivePrice F s.ξ)-(g+D*s.b)*K*exp s.ξ-g*Cb s.b

def shear (x k : ℝ) :=
  let l := log (1-1/x)+2*log 2/x
  (x-1)*l + (l+1/x-2*log 2*(x-1)/(x*x))*(k-x)
def stretch (x k : ℝ) := exp (-2*log 2/x)*(x+(1+2*log 2/x)*(k-x))
def trueRaw (s : Scene) (g D S k n m : ℝ) :=
  raw s g ((1+g)*D) S k (sixK k) (sixW k) n m

def GoodSlope (positive : Bool) (m : ℝ) : Prop :=
  if positive then m = 0 ∨ m = 1/2 ∨ m = M else m = 0

def tax (positive : Bool) : ℝ := if positive then 0.038 else 0

end JointEntropy.Hex.Eval
