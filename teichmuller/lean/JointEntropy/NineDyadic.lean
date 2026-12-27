import JointEntropy.NineCells

namespace JointEntropy.Nine.Check
open JointEntropy.Cert

def dyadic9 (j : ℕ) : I :=
  ⟨Cert.S/1048576 * 2^j, Cert.S/1048576 * 2^(j+1), true⟩

theorem holds9 {x : ℝ} {j : ℕ} (hx : x ∈ Set.Icc ((2:ℝ)^j/1048576) (2^(j+1)/1048576)) :
    (dyadic9 j).Holds x := by
  have he (i : ℕ) : v (Cert.S/1048576*2^i) = (2:ℝ)^i/1048576 := by
    have h : Cert.S/1048576 = (953674316406250000000000000000000000:ℤ) := by decide +kernel
    rw [v,h]
    norm_num [Cert.S]
    ring
  intro _
  simpa only [dyadic9, he, Set.mem_Icc] using hx

end JointEntropy.Nine.Check
