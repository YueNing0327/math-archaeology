import JointEntropy.ThreeDefs

/-! The pay on the one-dimensional transverse base at fixed height. -/
noncomputable section
namespace JointEntropy.Grid.Three
variable {m : ℕ}

def flat (w : Pt 2 → ℝ) (i : Fin 2) (D : Window m) (t : ℝ) :=
  weightSum (fun x => avg x (fun y => w (i.insertNth t y))) (base D i)

end JointEntropy.Grid.Three

