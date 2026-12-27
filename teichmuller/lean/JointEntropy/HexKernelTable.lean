import JointEntropy.CellsHexKernel
import JointEntropy.HexKernelSound
import JointEntropy.HexKernelEdges

open Set
namespace JointEntropy.Hex
namespace Check
open JointEntropy.Cert

private theorem read_kernel {old : Bool} {Q C D : ℤ} {u p y m : ℝ}
    (cov : Covered (kernelTest old (q Q) (q C) (q D)) (bounds 1 900) exponents)
    (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hu : u ∈ Icc (0.001:ℝ) 0.90)
    (hy : 0 ≤ y) (hy' : (Q:ℝ)/1000=0 ∨ y ≤ (Q:ℝ)/1000)
    (hm : m ∈ Icc (0:ℝ) 0.30) :
    effective old p y u ≤ 2*reward ((C:ℝ)/1000-(D:ℝ)/1000*m) m u := by
  have he : exponents.Holds p := by
    intro _
    norm_num [exponents,Cert.v,Cert.S]
    constructor <;> linarith only [hp.1,hp.2]
  have hU : (bounds 1 900).Holds u := by
    apply bounds_holds
    constructor <;> norm_num <;> linarith only [hu.1,hu.2]
  obtain ⟨_,_,_,h₁,h₂,h⟩ := cov.sound hU he
  exact kernel_sound (holds_q _) (holds_q _) (holds_q _) h₁ h₂
    (by linarith only [hp.1]) ⟨by linarith only [hu.1],by linarith only [hu.2]⟩ hy hy' hm h

set_option maxHeartbeats 800000 in
theorem middle_kernel {old : Bool} {Q C d u p y m : ℝ}
    (ht : Triple old Q C d) (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hu : u ∈ Icc (0.001:ℝ) 0.90)
    (hy : 0 ≤ y) (hy' : Q=0 ∨ y ≤ Q) (hm : m ∈ Icc (0:ℝ) 0.30) :
    effective old p y u ≤ 2*reward (C-d*m) m u := by
  rcases ht with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · convert read_kernel (y := y) table_0 hp hu hy (by norm_num) hm using 1; norm_num
  · convert read_kernel (y := y) table_1 hp hu hy (by norm_num at hy' ⊢; exact hy') hm using 1; norm_num
  · convert read_kernel (y := y) table_2 hp hu hy (by norm_num at hy' ⊢; exact hy') hm using 1; norm_num
  · convert read_kernel (y := y) table_3 hp hu hy (by norm_num at hy' ⊢; exact hy') hm using 1; norm_num
  · convert read_kernel (y := y) table_4 hp hu hy (by norm_num at hy' ⊢; exact hy') hm using 1; norm_num
  · convert read_kernel (y := y) table_5 hp hu hy (by norm_num at hy' ⊢; exact hy') hm using 1; norm_num
  · convert read_kernel (y := y) table_6 hp hu hy (by norm_num at hy' ⊢; exact hy') hm using 1; norm_num
  · convert read_kernel (y := y) table_7 hp hu hy (by norm_num) hm using 1; norm_num

end Check

theorem kernel_bound {old : Bool} {Q C d u p y m : ℝ}
    (ht : Triple old Q C d) (hp : p ∈ Icc (7.91633:ℝ) 7.916331)
    (hu : u ∈ Icc (0:ℝ) 1)
    (hy : 0 ≤ y) (hy' : Q=0 ∨ y ≤ Q) (hm : m ∈ Icc (0:ℝ) 0.30) :
    effective old p y u ≤ 2*reward (C-d*m) m u := by
  by_cases he : u ≤ 0.001 ∨ 0.90 ≤ u
  · exact edge_bound ht hp hu he hy hy' hm
  have he := not_or.mp he
  have he := And.intro (lt_of_not_ge he.1) (lt_of_not_ge he.2)
  exact Check.middle_kernel ht hp ⟨he.1.le,he.2.le⟩ hy hy' hm

end JointEntropy.Hex
