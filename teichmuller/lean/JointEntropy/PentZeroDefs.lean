import JointEntropy.IntervalExp

noncomputable section
open Real Set
namespace JointEntropy.Grid.PentProjection.Zero
set_option maxHeartbeats 1000000
variable {p L t v a b c u w D h x y z : ℝ}

open JointEntropy.Cert
def pt (k : ℕ) : I := ⟨k*10^30,k*10^30,true⟩
structure Box where
  l : ℕ
  h : ℕ
  a : ℕ
  b : ℕ
structure Band where
  mode : ℕ
  tau : ℕ
  top : ℕ
  fee : ℕ
inductive Tree where
  | left (mid : ℕ) (low high : Tree)
  | up (mid : ℕ) (low high : Tree)
  | cell (d x n g j : ℕ)

def tangentI (W D A X N U : I) :=
  (q 1000-U)*W + (q 3000-D)*U + (U-A)*N + (X-U)*(q 1000-A/X)
def upperI (B : I) :=
  let t := q 1000-B
  let s := t*t
  let u := s*s
  q 895*(q 1000-u*u*s/(q 1000-q 589*B))
def support (g a u : I) := u + q 600*a*(q 3000*g-g*g*g*u)
def costLog (g j a M u : I) := u + q 600*a*(q 1000+j-g*u/M)
def check (m : Band) (b : Box) (d x n g j : ℕ) :=
  let l := pt b.l; let h := pt b.h; let a := pt b.a; let B := pt b.b
  let D := pt d; let X := pt x; let N := pt n; let G := pt g; let J := pt j
  let T := pt m.tau; let M := pt m.top
  let W := upperI B - (if m.mode = 0 then G else q 0)
  let test := fun C => (tangentI W D a X N a).le C && (tangentI W D a X N (q 1000)).le C
  D.pos && (D*D*h).le (q 4000) && X.pos && (q 1000).le (X*N.exp) &&
    (if m.mode = 0 then (G*G).le (pt m.fee*l) && test l
    else if m.mode = 1 then G.pos && test ((q 1000-T)*l +
      (support G a (T*l)).cap (support G a h) - q 600*a*D)
    else G.pos && J.exp.le G && test (l-T+(costLog G J a M T).cap (costLog G J a M M)))

def verify (m : Band) (b : Box) : Tree → Bool
  | .left i c d => verify m {b with h := i} c && verify m {b with l := i} d
  | .up i c d => verify m {b with b := i} c && verify m {b with a := i} d
  | .cell d x n g j => check m b d x n g j

end JointEntropy.Grid.PentProjection.Zero
