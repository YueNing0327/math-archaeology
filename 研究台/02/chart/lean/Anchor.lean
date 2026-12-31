/-
SPDX-License-Identifier: Apache-2.0
Testing a family of two-by-two square-zero matrices with one scalar per tested pair.
-/
import Chart

namespace DeskChart

variable {K : Type} [Field K]

def readout (A B : Mat K) : K := ((A+B)^2) 0 0

theorem readout_symm (A B : Mat K) : readout A B = readout B A := by
  unfold readout
  rw [add_comm]

theorem line_of_det (u v : K × K) (hu : u ≠ 0)
    (d : u.1 * v.2 - u.2 * v.1 = 0) : ∃ a : K, v = a • u := by
  have uv := sub_eq_zero.mp d
  by_cases e : u.1 = 0
  · have f : u.2 ≠ 0 := fun n => hu (Prod.ext e n)
    refine ⟨v.2 / u.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst,smul_eq_mul,e,mul_zero]
      exact (mul_eq_zero.mp (uv.symm.trans (by simp [e]))).resolve_left f
    · simp [f]
  · refine ⟨v.1 / u.1, Prod.ext ?_ ?_⟩
    · simp [e]
    · simp only [Prod.smul_snd,smul_eq_mul]
      field_simp
      exact (mul_comm _ _).trans (uv.trans (mul_comm _ _))

variable [CharP K 2]

theorem chart_pair (u v : K × K) :
    (chart u + chart v)^2 = (u.1*v.2-u.2*v.1)^2 • (1 : Mat K) := by
  have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chart,pow_two, Matrix.mul_apply,Fin.sum_univ_two] <;>
    ring_nf <;> simp [two]

theorem chart_readout (u v : K × K) :
    readout (chart u) (chart v) = (u.1*v.2-u.2*v.1)^2 := by
  simp [readout,chart_pair]

variable [IsAlgClosed K]

/-- Both catalogue results contribute to this matrix-level normalization. -/
theorem parameter_pair {A B : Mat K} (hA : A^2 = 0) (hB : B^2 = 0) :
    ∃ u v : K × K, A = chart u ∧ B = chart v := by
  obtain ⟨u,hu,_⟩ := (bridges_to_liuxiv A).mp hA
  have mem : B ∈ Set.range (@chart K _) := by rw [liuxiv_to_bridges.2]; exact hB
  obtain ⟨v,hv⟩ := mem
  exact ⟨u,v,hu,hv.symm⟩

theorem one_entry {A B : Mat K} (hA : A^2 = 0) (hB : B^2 = 0) :
    (A+B)^2 = readout A B • (1 : Mat K) := by
  obtain ⟨u,v,rfl,rfl⟩ := parameter_pair hA hB
  rw [chart_pair,chart_readout]

theorem one_entry_iff {A B : Mat K} (hA : A^2 = 0) (hB : B^2 = 0) :
    readout A B = 0 ↔ (A+B)^2 = 0 := by
  constructor
  · intro h; rw [one_entry hA hB,h,zero_smul]
  · intro h; simp [readout,h]

/-- A zero anchor is forbidden here; no condition B ≠ 0 is needed. -/
theorem readout_iff_smul {A B : Mat K} (hA : A^2 = 0) (hB : B^2 = 0) (nz : A ≠ 0) :
    readout A B = 0 ↔ ∃ c : K, B = c • A := by
  constructor
  · obtain ⟨u,v,rfl,rfl⟩ := parameter_pair hA hB
    intro eq
    rw [chart_readout] at eq
    have hu : u ≠ 0 := by rintro rfl; exact nz chart_zero
    obtain ⟨a,rfl⟩ := line_of_det u v hu (sq_eq_zero_iff.mp eq)
    exact ⟨a^2,chart_scale _ _⟩
  · rintro ⟨c,rfl⟩
    apply (one_entry_iff hA hB).mpr
    have z : A * A = 0 := by rwa [← pow_two]
    simp [pow_two, add_mul, mul_add, z]

theorem anchor_iff {ι : Type*} (M : ι → Mat K) (h : ∀ i, M i ^ 2 = 0)
    (r : ι) (hr : M r ≠ 0) :
    (∀ i, readout (M r) (M i) = 0) ↔ ∀ i j, M i * M j = 0 := by
  constructor
  · intro ok i j
    obtain ⟨a,ha⟩ := (readout_iff_smul (h r) (h i) hr).mp (ok i)
    obtain ⟨b,hb⟩ := (readout_iff_smul (h r) (h j) hr).mp (ok j)
    rw [ha,hb,smul_mul_assoc,mul_smul_comm,← pow_two,h r,smul_zero,smul_zero]
  · intro ann i
    apply (one_entry_iff (h r) (h i)).mpr
    simp [pow_two,add_mul,mul_add,ann]

omit [CharP K 2] [IsAlgClosed K] in
theorem all_combinations {ι : Type*} (M : ι → Mat K) (ann : ∀ i j, M i * M j = 0)
    (s : Finset ι) (c : ι → K) : (∑ i ∈ s, c i • M i)^2 = 0 := by
  simp [pow_two, Finset.sum_mul, Finset.mul_sum, ann]

end DeskChart
