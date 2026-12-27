import JointEntropy.RampFinish

/-! On the 3D problem's two-dimensional face, reduce arbitrary grid sets
to rectangles by splitting at missing lines. This is a statement on
physical jumps, not an a priori connectedness assumption. -/
noncomputable section
open MeasureTheory Set Function Teichmuller
open scoped Classical
namespace JointEntropy.Grid.Three
variable {m : ℕ}

abbrev Board (m : ℕ) := Set (Cell 2 m)
abbrev Window (m : ℕ) := Fin 2 → Set (Fin m)
def project (A : Board m) (i : Fin 2) := (fun x => x i) '' A
def frame (D : Window m) : Board m := univ.pi D
def opposite (i : Fin 2) := i.succAbove 0
def base (D : Window m) (i : Fin 2) := {x : Cell 1 m | x 0 ∈ D (opposite i)}
def spanOK (X : Set (Fin m)) := X.Nonempty ∧ OrdConnected X
def valid (D : Window m) := ∀ i, spanOK (D i)
def count [NeZero m] (X : Set (Fin m)) : ℝ := if 0 ∈ X then 1 else 2
def eta [NeZero m] (p : ℝ) (X : Set (Fin m)) := if 0 ∈ X then 0 else heightFactor p (frac X)
def edgeBot (j : Fin m) := (j.val:ℝ)/m
def rise (X : Set (Fin m)) (w : ℝ → ℝ) :=
  ∑ j, X.indicator (fun i => w (edgeTop i) - w (edgeBot i)) j

def delta (w : Pt 2 → ℝ) (i : Fin 2) (x : Cell 2 m) :=
  avg x (fun y => w (update y i (edgeTop (x i))) - w (update y i (edgeBot (x i))))
def margin (g : Pt 2 → ℝ) (w : Fin 2 → Pt 2 → ℝ) (x : Cell 2 m) :=
  avg x g / (m:ℝ) - ∑ i, delta (w i) i x
def fenceNet (w : Pt 2 → ℝ) (i : Fin 2) (A : Board m) :=
  (m:ℝ)*gridCost w i A - weightSum (delta w i) A
def floorSum [NeZero m] (w : Pt 2 → ℝ) (i : Fin 2) (D : Window m) :=
  count (D i) * weightSum (fun x => avg x (fun y => w (i.insertNth 0 y))) (base D i)
def rectPay [NeZero m] (w : Pt 2 → ℝ) (i : Fin 2) (D : Window m) :=
  weightSum (delta w i) (frame D) + floorSum w i D
def rectVol (D : Window m) := (m:ℝ)*frac (D 0)*frac (D 1)
def normCharge [NeZero m] (a : Table 3) (p : ℝ) (k : Fin 3) (D : Window m) :=
  rectVol D * (edgeMean a p k k -
    ∑ i : Fin 2, marginal a p k (axis k i)*eta p (D i))
def sideCharge [NeZero m] (a : Table 3) (p : ℝ) (k : Fin 3) (i : Fin 2) (D : Window m) :=
  rectVol D * (edgeMean a p (axis k i) (axis k i) +
    2 * marginal a p (axis k i) k * (count (D i)/frac (D i)) +
    marginal a p (axis k i) (axis k (opposite i)) *
      (count (D i)*frac (D (opposite i))/frac (D i)))

def Rectangles (g : Pt 2 → ℝ) (w : Fin 2 → Pt 2 → ℝ) : Prop :=
  ∀ (m : ℕ) [NeZero m] (D : Window m), valid D →
    weightSum (margin g w) (frame D) ≤ ∑ i, floorSum (w i) i D

end JointEntropy.Grid.Three
