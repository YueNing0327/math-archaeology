import Fawzi.BExterior
import Fawzi.BPencil
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # B: linear compression of the moment kernel

On each upper antidiagonal we solve a square weighted Vandermonde system.
No restriction on the size of the central square is needed: in particular
short antidiagonals and empty antidiagonals are included in the argument.
-/

namespace Fawzi.B

variable {K : Type*} [Field K] {m h r s : ℕ}

def centerIndex (hm : m = 2*h+r) (i : Fin r) : Fin m :=
  ⟨h + i.val, by omega⟩

theorem centerIndex_injective (hm : m = 2*h+r) :
    Function.Injective (centerIndex hm) := by
  intro i j hij
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij : h + i.val = h + j.val))

theorem mem_center_iff (hm : m = 2*h+r) (i : Fin m) :
    i ∈ Set.range (centerIndex hm) ↔ h ≤ i.val ∧ i.val + h < m := by
  constructor
  · rintro ⟨j, rfl⟩
    dsimp [centerIndex]
    omega
  · intro hi
    refine ⟨⟨i.val-h, by omega⟩, Fin.ext ?_⟩
    dsimp [centerIndex]
    omega

def centerBlock (hm : m = 2*h+r) (Z : Matrix (Fin m) (Fin m) K) : Matrix (Fin r) (Fin r) K :=
  Z.submatrix (centerIndex hm) (centerIndex hm)

/-- The exterior unknowns and the moment conditions have the same cardinality.
Injectivity therefore also supplies existence, for arbitrary right hand sides. -/
theorem weighted_solve [CharZero K] (t : Finset (Fin m × Fin m))
    (ht : t ⊆ upperLine m s) (b : Fin t.card → K) :
    ∃ v : ↥t → K, ∀ a : Fin t.card,
      ∑ p : ↥t, weight K p.val * ((p.val.1.val + 1 : ℕ) : K) ^ a.val * v p = b a := by
  let f : (↥t → K) →ₗ[K] (Fin t.card → K) :=
    { toFun := fun v a =>
        ∑ p : ↥t, weight K p.val * ((p.val.1.val + 1 : ℕ) : K) ^ a.val * v p
      map_add' := by
        intro x y
        funext a
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext a
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _ }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact weighted_unique t ht v fun a => congrFun hv a
  have hs : Function.Surjective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hi
    simp only [Module.finrank_pi, Fintype.card_coe, Fintype.card_fin]
  obtain ⟨v, hv⟩ := hs b
  exact ⟨v, fun a => congrFun hv a⟩

/-- Reducing a weighted sum with zero contribution on the central part. -/
theorem line_sum_exterior (h s : ℕ) (f : Fin m × Fin m → K)
    (hf : ∀ p ∈ upperLine m s, p ∉ outsideLine m h s → f p = 0) :
    ∑ p ∈ upperLine m s, f p = ∑ p : ↥(outsideLine m h s), f p.val := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach]
  exact (Finset.sum_subset (outsideLine_subset m h s) hf).symm

/-- Extend arbitrary central entries on one line without altering them. -/
theorem extend_line [CharZero K] (h s : ℕ) (x : Fin m × Fin m → K) :
    ∃ y : Fin m × Fin m → K,
      (∀ p ∉ outsideLine m h s, y p = x p) ∧
      ∀ a : ℕ, a < min h (upperLine m s).card →
        ∑ p ∈ upperLine m s, weight K p * ((p.1.val + 1 : ℕ) : K) ^ a * y p = 0 := by
  let t := outsideLine m h s
  let w := fun (p : Fin m × Fin m) (a : ℕ) =>
    weight K p * ((p.1.val + 1 : ℕ) : K) ^ a
  obtain ⟨v, hv⟩ := weighted_solve t (outsideLine_subset m h s)
    (fun a => -(∑ p ∈ upperLine m s, w p a.val * x p))
  let z := fun p => if hp : p ∈ t then v ⟨p, hp⟩ else 0
  refine ⟨fun p => x p + z p, ?_, ?_⟩
  · intro p hp
    simp [z, t, hp]
  intro a ha
  have ha' : a < t.card := by rwa [outsideLine_card]
  simp only [mul_add, Finset.sum_add_distrib]
  have he : (∑ p ∈ upperLine m s, w p a * z p) =
      -(∑ p ∈ upperLine m s, w p a * x p) := by
    rw [line_sum_exterior h s (fun p => w p a * z p)]
    · refine Eq.trans ?_ (hv ⟨a,ha'⟩)
      apply Finset.sum_congr rfl
      intro p _
      simp [z, w, t, p.property]
    · intro p _ hp
      simp [z, t, hp]
  exact (congrArg ((∑ p ∈ upperLine m s, w p a * x p) + ·) he).trans (add_neg_cancel _)

/-- The linewise solutions assemble to a symmetric global solution. -/
theorem centerBlock_surjective [CharZero K] (hm : m = 2*h+r)
    (C : Matrix (Fin r) (Fin r) K) (hC : C.IsSymm) :
    ∃ Z : Matrix (Fin m) (Fin m) K, Z.IsSymm ∧ MomentZero Z h ∧ centerBlock hm Z = C := by
  let e (p : Fin r × Fin r) := (centerIndex hm p.1, centerIndex hm p.2)
  have he : Function.Injective e := by
    intro p q hpq
    exact Prod.ext (centerIndex_injective hm (congrArg Prod.fst hpq))
      (centerIndex_injective hm (congrArg Prod.snd hpq))
  let x := Function.extend e (fun p => C p.1 p.2) (fun _ => 0)
  choose y hy using fun s => extend_line h s x
  let Z := Matrix.of fun i j : Fin m => y (i.val+j.val) (min i j, max i j)
  have hs : Z.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    dsimp [Z]
    rw [Nat.add_comm, min_comm, max_comm]
  have hu (i j : Fin m) (hij : i ≤ j) (s : ℕ) (hsum : i.val + j.val = s) :
      Z i j = y s (i,j) := by
    dsimp [Z]
    rw [min_eq_left hij, max_eq_right hij, hsum]
  refine ⟨Z, hs, ?_, ?_⟩
  · intro s a ha
    refine Eq.trans ?_ ((hy s).2 a ha)
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hsum, hij⟩ := mem_upperLine_iff.mp hp
    rw [hu _ _ hij s hsum]
  have hc (i j : Fin r) (hij : i ≤ j) :
      Z (centerIndex hm i) (centerIndex hm j) = C i j := by
    have hij' : centerIndex hm i ≤ centerIndex hm j := Nat.add_le_add_left hij h
    rw [hu _ _ hij' _ rfl]
    refine Eq.trans ((hy _).1 _ ?_) (he.extend_apply _ (fun _ => 0) (i,j))
    intro hp
    have hp' := (Finset.mem_filter.mp hp).2
    dsimp [centerIndex] at hp'
    omega
  ext i j
  change Z (centerIndex hm i) (centerIndex hm j) = C i j
  rcases le_total i j with hij | hji
  · exact hc i j hij
  · exact (hs.apply _ _).trans ((hc j i hji).trans (hC.apply _ _))

/-- There is no freedom left on the exterior positions after compression. -/
theorem centerBlock_injective_zero [CharZero K] (hm : m = 2*h+r)
    (Z : Matrix (Fin m) (Fin m) K) (hs : Z.IsSymm) (hz : MomentZero Z h)
    (hc : centerBlock hm Z = 0) : Z = 0 := by
  have hi (s : ℕ) (p : Fin m × Fin m) (hp : p ∈ upperLine m s)
      (he : p ∉ outsideLine m h s) : Z p.1 p.2 = 0 := by
    have hmid : h ≤ p.1.val ∧ p.2.val + h < m := by
      by_contra hn
      exact he (Finset.mem_filter.mpr ⟨hp,hn⟩)
    have hij := (mem_upperLine_iff.mp hp).2
    obtain ⟨i,hi⟩ := (mem_center_iff hm p.1).mpr (by omega)
    obtain ⟨j,hj⟩ := (mem_center_iff hm p.2).mpr (by omega)
    rw [← hi, ← hj]
    exact congrFun (congrFun hc i) j
  have hu (i j : Fin m) (hij : i ≤ j) : Z i j = 0 := by
    let s := i.val + j.val
    have hp : (i,j) ∈ upperLine m s := mem_upperLine_iff.mpr ⟨rfl, hij⟩
    by_cases he : (i,j) ∈ outsideLine m h s
    · have hzero : (fun p : ↥(outsideLine m h s) => Z p.val.1 p.val.2) = 0 := by
        apply weighted_unique _ (outsideLine_subset m h s)
        intro a
        refine Eq.trans ?_ (hz s a.val (by rw [← outsideLine_card]; exact a.isLt))
        symm
        unfold moment
        apply line_sum_exterior
        intro p hp' he'
        rw [hi s p hp' he', mul_zero]
      exact congrFun hzero ⟨(i,j),he⟩
    · exact hi s _ hp he
  ext i j
  rcases le_total i j with hij | hji
  · exact hu i j hij
  · exact (hs.apply _ _).trans (hu j i hji)

/-- The missing scalar condition on the central square is exactly the
trace pairing with the projector used in the integer pencil. -/
theorem trace_centralMatrix_mul (hm : m = 2*h+r) (Z : Matrix (Fin m) (Fin m) K) :
    (centralMatrix K m h * Z).trace = (centerBlock hm Z).trace := by
  have hd (i : Fin m) :
      (centralMatrix K m h * Z) i i = if h ≤ i.val ∧ i.val + h < m then Z i i else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [centralMatrix, ite_mul]
    · intro j _ hj
      simp [centralMatrix, Ne.symm hj]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, hd, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i _ => centerIndex hm i) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_center_iff hm _).mp ⟨i, rfl⟩⟩
  · intro i _ j _ heq
    exact centerIndex_injective hm heq
  · intro i hi
    obtain ⟨j, hj⟩ := (mem_center_iff hm _).mpr (Finset.mem_filter.mp hi).2
    exact ⟨j, Finset.mem_univ _, hj⟩
  · intro i _
    rfl

section Spaces

variable (K : Type*) [Field K] (m h r : ℕ)

def symmetricSpace : Submodule K (Matrix (Fin r) (Fin r) K) where
  carrier := {C | C.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' hx hy := Matrix.IsSymm.add hx hy
  smul_mem' c _ hx := Matrix.IsSymm.smul hx c

def symmetricTraceZero : Submodule K (Matrix (Fin r) (Fin r) K) where
  carrier := {C | C.IsSymm ∧ C.trace = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨Matrix.IsSymm.add hx.1 hy.1, by simp [Matrix.trace_add, hx.2, hy.2]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨Matrix.IsSymm.smul hx.1 c, by simp [Matrix.trace_smul, hx.2]⟩

/-- The space called B₀ in the manuscript. -/
def momentSpace : Submodule K (Matrix (Fin m) (Fin m) K) where
  carrier := {Z | Z.IsSymm ∧ MomentZero Z h}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp [MomentZero, moment]⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨Matrix.IsSymm.add hx.1 hy.1, ?_⟩
    intro s a ha
    have he : moment (x+y) s a = moment x s a + moment y s a := by
      simp only [moment, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    rw [he, hx.2 s a ha, hy.2 s a ha, add_zero]
  smul_mem' := by
    intro c x hx
    refine ⟨Matrix.IsSymm.smul hx.1 c, ?_⟩
    intro s a ha
    have he : moment (c • x) s a = c * moment x s a := by
      simp only [moment, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
    rw [he, hx.2 s a ha, mul_zero]

/-- B is B₀ with the extra trace condition. -/
def momentKernel : Submodule K (Matrix (Fin m) (Fin m) K) where
  carrier := {Z | Z ∈ momentSpace K m h ∧ (centralMatrix K m h * Z).trace = 0}
  zero_mem' := ⟨(momentSpace K m h).zero_mem, by simp⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(momentSpace K m h).add_mem hx.1 hy.1,
      by simp [mul_add, Matrix.trace_add, hx.2, hy.2]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨(momentSpace K m h).smul_mem c hx.1,
      by simp [Matrix.trace_smul, hx.2]⟩

end Spaces

def centralCompression (K : Type*) [Field K] (hm : m = 2*h+r) :
    momentSpace K m h →ₗ[K] symmetricSpace K r where
  toFun Z := ⟨centerBlock hm Z.val, Z.property.1.submatrix _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem centralCompression_bijective [CharZero K] (hm : m = 2*h+r) :
    Function.Bijective (centralCompression K hm) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ
    exact Subtype.ext (centerBlock_injective_zero hm Z.val Z.property.1 Z.property.2
      (congrArg Subtype.val hZ))
  · intro C
    obtain ⟨Z, hs, hz, hc⟩ := centerBlock_surjective hm C.val C.property
    exact ⟨⟨Z, hs, hz⟩, Subtype.ext hc⟩

noncomputable def centralCompressionEquiv (K : Type*) [Field K] [CharZero K]
    (hm : m = 2*h+r) : momentSpace K m h ≃ₗ[K] symmetricSpace K r :=
  LinearEquiv.ofBijective _ (centralCompression_bijective hm)

def centralCompression_traceZero (K : Type*) [Field K] (hm : m = 2*h+r) :
    momentKernel K m h →ₗ[K] symmetricTraceZero K r where
  toFun Z := ⟨centerBlock hm Z.val, Z.property.1.1.submatrix _,
    (trace_centralMatrix_mul hm Z.val).symm.trans Z.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem centralCompression_traceZero_bijective [CharZero K] (hm : m = 2*h+r) :
    Function.Bijective (centralCompression_traceZero K hm) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ
    exact Subtype.ext (centerBlock_injective_zero hm Z.val Z.property.1.1 Z.property.1.2
      (congrArg Subtype.val hZ))
  · intro C
    obtain ⟨Z, hs, hz, hc⟩ := centerBlock_surjective hm C.val C.property.1
    have ht : (centralMatrix K m h * Z).trace = 0 := by
      rw [trace_centralMatrix_mul hm, hc, C.property.2]
    exact ⟨⟨Z, ⟨hs,hz⟩, ht⟩, Subtype.ext hc⟩

noncomputable def centralCompressionTraceZeroEquiv (K : Type*) [Field K] [CharZero K]
    (hm : m = 2*h+r) : momentKernel K m h ≃ₗ[K] symmetricTraceZero K r :=
  LinearEquiv.ofBijective _ (centralCompression_traceZero_bijective hm)

end Fawzi.B

