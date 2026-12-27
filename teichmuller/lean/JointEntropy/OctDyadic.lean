import JointEntropy.OctCells

namespace JointEntropy.Oct.Check
open JointEntropy.Cert

def dyadic8 (j : ℕ) : I :=
  ⟨Cert.S/4194304 * 2^j, Cert.S/4194304 * 2^(j+1), true⟩

theorem holds8 {x : ℝ} {j : ℕ} (hx : x ∈ Set.Icc ((2:ℝ)^j/4194304) (2^(j+1)/4194304)) :
    (dyadic8 j).Holds x := by
  have he (i : ℕ) : v (Cert.S/4194304*2^i) = (2:ℝ)^i/4194304 := by
    have h : Cert.S/4194304 = (238418579101562500000000000000000000:ℤ) := by decide +kernel
    rw [v,h]
    norm_num [Cert.S]
    ring
  intro _
  simpa only [dyadic8, he, Set.mem_Icc] using hx

end JointEntropy.Oct.Check


