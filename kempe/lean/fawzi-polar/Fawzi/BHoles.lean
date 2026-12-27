import Fawzi.BPathDefs
import Fawzi.BGTDefs
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Finset.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-! # Holes in a maximal support are strict interlacing patterns

The two possible moves of an occupied row of the triangle are equivalent to the
weak/strict interlacing of the complementary rows. Counting prefixes makes the
endpoint conventions (including empty rows) explicit. -/

open Finset
noncomputable section
namespace Fawzi.B.Holes

def prefixCount (s : Finset ℕ) (x : ℕ) : ℕ := Nat.count (· ∈ s) x

variable {q n r : ℕ} {s t : Finset ℕ}

theorem prefixCount_le (s : Finset ℕ) (x : ℕ) : prefixCount s x ≤ s.card := by
  rw [prefixCount, Nat.count_eq_card_filter_range, filter_mem_eq_inter]
  exact card_le_card inter_subset_right

theorem prefixCount_order (hs : s.card = r) (i : Fin r) :
    prefixCount s (s.orderEmbOfFin hs i) = i.val := by
  let p : ℕ → Prop := (· ∈ s)
  have hf : (Set.ofPred p).Finite := s.finite_toSet
  have hfs : hf.toFinset = s := coe_injective hf.coe_toFinset
  have hi : i.val < hf.toFinset.card := by rw [hfs, hs]; exact i.isLt
  have he : Nat.nth p i.val = s.orderEmbOfFin hs i := by
    rw [Nat.nth_eq_orderEmbOfFin hf hi]
    have heq (u : Finset ℕ) (h : u = s) (hᵢ : i.val < u.card) :
        u.orderEmbOfFin rfl ⟨i.val, hᵢ⟩ = s.orderEmbOfFin hs i := by
      subst u
      rw [orderEmbOfFin_eq_orderEmbOfFin_iff]
    exact heq _ hfs hi
  rw [← he]
  exact Nat.count_nth_of_lt_card_finite hf hi

theorem order_lt_iff (hs : s.card = r) (i : Fin r) (x : ℕ) :
    s.orderEmbOfFin hs i < x ↔ i.val < prefixCount s x := by
  rw [← prefixCount_order hs i]
  exact ⟨Nat.count_strict_mono (p := (· ∈ s)) (s.orderEmbOfFin_mem hs i),
    fun h => lt_of_not_ge fun hc => not_le.mpr h (Nat.count_monotone (· ∈ s) hc)⟩

theorem prefixCount_compl (hs : s ⊆ range n) (x : ℕ) :
    prefixCount (range n \ s) x + prefixCount s x = min n x := by
  simp only [prefixCount, Nat.count_eq_card_filter_range, filter_mem_eq_inter]
  have h : range x ∩ (range n \ s) = (range x ∩ range n) \ (range x ∩ s) := by
    ext; simp only [mem_inter, mem_sdiff]; tauto
  have hsub : range x ∩ s ⊆ range x ∩ range n := inter_subset_inter Subset.rfl hs
  rw [h, card_sdiff_of_subset hsub, Nat.sub_add_cancel (card_le_card hsub)]
  rcases le_total x n with hx|hx
  · rw [inter_eq_left.mpr (range_mono hx), card_range, min_eq_right hx]
  · rw [inter_eq_right.mpr (range_mono hx), card_range, min_eq_left hx]

def Step (s t : Finset ℕ) : Prop :=
  ∀ i (hi : i < s.card) (hj : i < t.card),
    let a := t.orderEmbOfFin rfl ⟨i, hj⟩
    let b := s.orderEmbOfFin rfl ⟨i, hi⟩
    b ≤ a ∧ a ≤ b+1

theorem step_iff_prefix (hst : s.card = t.card) :
    Step s t ↔ ∀ x, prefixCount t x ≤ prefixCount s x ∧
      prefixCount s x ≤ prefixCount t (x+1) := by
  constructor
  · intro h x
    constructor
    · by_contra! hlt
      have hi := hlt.trans_le (prefixCount_le t x)
      have hle := (h _ (by omega) hi).1
      have hlt' := (order_lt_iff rfl ⟨_, hi⟩ x).mpr hlt
      exact lt_irrefl _ ((order_lt_iff rfl _ x).mp (hle.trans_lt hlt'))
    · by_contra! hlt
      have hi := hlt.trans_le (prefixCount_le s x)
      have hle := (h _ hi (by omega)).2
      have hlt' := (order_lt_iff rfl ⟨_, hi⟩ x).mpr hlt
      exact lt_irrefl _ ((order_lt_iff rfl _ (x+1)).mp (hle.trans_lt (Nat.succ_lt_succ hlt')))
  · intro h i hi hj
    let a := t.orderEmbOfFin rfl ⟨i, hj⟩
    let b := s.orderEmbOfFin rfl ⟨i, hi⟩
    have ha := (order_lt_iff rfl ⟨i, hj⟩ (a+1)).mp (Nat.lt_succ_self a)
    have hb := (order_lt_iff rfl ⟨i, hi⟩ (b+1)).mp (Nat.lt_succ_self b)
    exact ⟨Nat.le_of_lt_succ ((order_lt_iff rfl ⟨i, hi⟩ _).mpr (ha.trans_le (h _).1)),
      Nat.le_of_lt_succ ((order_lt_iff rfl ⟨i, hj⟩ _).mpr (hb.trans_le (h _).2))⟩


def interlaces (y : Fin (r+1) → ℕ) (z : Fin r → ℕ) : Prop :=
  ∀ i, y i.castSucc ≤ z i ∧ z i < y i.succ

theorem interlaces_iff_prefix (hs : s.card = r) (ht : t.card = r+1) :
    interlaces (t.orderEmbOfFin ht) (s.orderEmbOfFin hs) ↔
      ∀ x, prefixCount s x ≤ prefixCount t x ∧ prefixCount t (x+1) ≤ prefixCount s x + 1 := by
  constructor
  · intro h x
    constructor
    · by_contra! hlt
      let i : Fin r := ⟨prefixCount t x, (hlt.trans_le (prefixCount_le s x)).trans_eq hs⟩
      have hi := (h i).1.trans_lt ((order_lt_iff hs i x).mpr hlt)
      exact lt_irrefl _ ((order_lt_iff ht i.castSucc x).mp hi)
    · by_contra! hlt
      have hle := (hlt.trans_le (prefixCount_le t (x+1))).trans_eq ht
      let i : Fin r := ⟨prefixCount s x, by omega⟩
      have hi := (h i).2.trans_le (Nat.le_of_lt_succ ((order_lt_iff ht i.succ (x+1)).mpr hlt))
      exact lt_irrefl _ ((order_lt_iff hs i x).mp hi)
  · intro h i
    let a := s.orderEmbOfFin hs i
    let b := t.orderEmbOfFin ht i.succ
    have ha := (order_lt_iff hs i (a+1)).mp (Nat.lt_succ_self a)
    have hb := (order_lt_iff ht i.succ (b+1)).mp (Nat.lt_succ_self b)
    refine ⟨Nat.le_of_lt_succ ((order_lt_iff ht i.castSucc _).mpr (ha.trans_le (h _).1)), ?_⟩
    exact (order_lt_iff hs i b).mpr (Nat.lt_of_succ_lt_succ (hb.trans_le (h b).2))

theorem step_iff_interlaces (hs : s ⊆ range n) (ht : t ⊆ range (n+1)) (hst : s.card = t.card)
    (hs' : (range n \ s).card = r) (ht' : (range (n+1) \ t).card = r+1) :
    Step s t ↔ interlaces ((range (n+1) \ t).orderEmbOfFin ht') ((range n \ s).orderEmbOfFin hs') := by
  rw [step_iff_prefix hst, interlaces_iff_prefix hs' ht']
  apply forall_congr'
  intro x
  have h1 := prefixCount_compl hs x
  have h2 := prefixCount_compl ht x
  have h3 := prefixCount_compl ht (x+1)
  rcases le_or_gt x n with h|h
  · omega
  · have he : prefixCount s x = s.card := by
      rw [prefixCount, Nat.count_eq_card_filter_range, filter_mem_eq_inter,
        inter_eq_right.mpr (hs.trans (range_mono h.le))]
    have hle := prefixCount_le t x
    omega

theorem range_order (n : ℕ) (i : Fin n) :
    (range n).orderEmbOfFin (card_range _) i = i.val := by
  exact congrFun (orderEmbOfFin_unique (card_range n)
    (f := fun i => i.val) (fun i => mem_range.mpr i.isLt) Fin.val_strictMono).symm i

theorem full_step (n : ℕ) : Step (range (n-1)) (range n) := by
  intro i hi hj
  have he (m : ℕ) (h : i < (range m).card) :
      (range m).orderEmbOfFin rfl ⟨i,h⟩ = i := by
    have hi' : i < m := by simpa using h
    exact (orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl :
      (range m).orderEmbOfFin rfl ⟨i,h⟩ =
        (range m).orderEmbOfFin (card_range m) ⟨i,hi'⟩).trans (range_order m _)
  dsimp only
  rw [he _ hi, he _ hj]
  omega

abbrev Paths (q r : ℕ) := {u : ℕ → Finset ℕ // PathRows q (q+r) u}

theorem finite_paths (q r : ℕ) : Finite (Paths q r) := by
  let code (u : Paths q r) (i : Fin (q+r)) : ↥(range (q+r)).powerset :=
    ⟨u.val i, mem_powerset.mpr ((u.property.1 i).trans (range_mono (Nat.sub_le ..)))⟩
  apply Finite.of_injective code
  intro u v he
  apply Subtype.ext
  funext i
  by_cases hi : i < q+r
  · exact congrArg Subtype.val (congrFun he ⟨i,hi⟩)
  · have h0 (w : Paths q r) : w.val i = ∅ := by
      exact card_eq_zero.mp (by rw [w.property.2.1, Nat.sub_eq_zero_of_le (by omega), min_zero])
    rw [h0, h0]

theorem subset_head (u : Paths q r) : u.val 0 ⊆ range (q+r) := by
  simpa using u.property.1 0

theorem card_head (u : Paths q r) : (u.val 0).card = q := by
  rw [u.property.2.1, Nat.sub_zero, min_eq_left (by omega)]

def gaps (u : Paths q r) : Finset ℕ := range (q+r) \ u.val 0

theorem card_gaps (u : Paths q r) : (gaps u).card = r := by
  rw [gaps, card_sdiff_of_subset (subset_head u), card_range, card_head]
  omega

def head (u : Paths q r) : Fin r → ℕ := (gaps u).orderEmbOfFin (card_gaps u)

theorem mono_head (u : Paths q r) : StrictMono (head u) :=
  (orderEmbOfFin _ _).strictMono

theorem head_lt (u : Paths q r) (i : Fin r) : head u i < q+r :=
  mem_range.mp (sdiff_subset ((gaps u).orderEmbOfFin_mem (card_gaps u) i))

theorem image_head (u : Paths q r) : univ.image (head u) = gaps u :=
  image_orderEmbOfFin_univ _ _

theorem recover_row (u : Paths q r) : range (q+r) \ univ.image (head u) = u.val 0 := by
  rw [image_head, gaps, Finset.sdiff_sdiff_eq_self (subset_head u)]

def tail (u : Paths q (r+1)) : Paths q r := by
  refine ⟨fun d => u.val (d+1), fun d => ?_, fun d => ?_, fun d => u.property.2.2 (d+1)⟩
  · exact (u.property.1 _).trans (range_mono (by omega))
  · rw [u.property.2.1, show q + (r+1) - (d+1) = q+r-d by omega]

theorem step_head (u : Paths q (r+1)) : Step ((tail u).val 0) (u.val 0) := u.property.2.2 0

theorem step_iff_heads (u : Paths q r) (v : Paths q (r+1)) :
    Step (u.val 0) (v.val 0) ↔ interlaces (head v) (head u) := by
  exact step_iff_interlaces (subset_head u) (subset_head v)
    ((card_head u).trans (card_head v).symm) (card_gaps u) (card_gaps v)

theorem tail_interlaces (u : Paths q (r+1)) : interlaces (head u) (head (tail u)) :=
  (step_iff_heads (tail u) u).mp (step_head u)

def Occupied (q : ℕ) (y : Fin r → ℕ) := range (q+r) \ univ.image y

theorem holes_subset {y : Fin r → ℕ} (hy : ∀ i, y i < q+r) :
    univ.image y ⊆ range (q+r) := by
  exact image_subset_iff.mpr (fun i _ => mem_range.mpr (hy i))

theorem occupied_card {y : Fin r → ℕ} (hy : StrictMono y) (hb : ∀ i, y i < q+r) :
    (Occupied q y).card = q := by
  rw [Occupied, card_sdiff_of_subset (holes_subset hb), card_image_of_injective _ hy.injective,
    card_range, card_univ, Fintype.card_fin]
  omega

theorem step_of_interlaces {y : Fin (r+1) → ℕ} (hy : StrictMono y) (hb : ∀ i, y i < q+(r+1))
    (u : Paths q r) (hi : interlaces y (head u)) : Step (u.val 0) (Occupied q y) := by
  have hcomp : range (q+r+1) \ Occupied q y = univ.image y :=
    Finset.sdiff_sdiff_eq_self (holes_subset hb)
  have hcard : (range (q+r+1) \ Occupied q y).card = r+1 := by
    rw [hcomp, card_image_of_injective _ hy.injective, card_univ, Fintype.card_fin]
  have horder := orderEmbOfFin_unique hcard
    (f := y) (fun i => by rw [hcomp]; exact mem_image_of_mem _ (mem_univ i)) hy
  apply (step_iff_interlaces (subset_head u) sdiff_subset
    ((card_head u).trans (occupied_card hy hb).symm) (card_gaps u) hcard).mpr
  exact (congrArg (fun z => interlaces z (head u)) horder).mp hi

def prepend {y : Fin (r+1) → ℕ} (hy : StrictMono y) (hb : ∀ i, y i < q+(r+1))
    (u : Paths q r) (hi : interlaces y (head u)) : Paths q (r+1) := by
  let v : ℕ → Finset ℕ
    | 0 => Occupied q y
    | d+1 => u.val d
  refine ⟨v, ?_, ?_, ?_⟩
  · rintro (_|d)
    · exact sdiff_subset
    · exact (u.property.1 d).trans (range_mono (by omega))
  · rintro (_|d)
    · exact (occupied_card hy hb).trans (min_eq_left (by omega)).symm
    · exact (u.property.2.1 d).trans (by rw [show q+(r+1)-(d+1) = q+r-d by omega])
  · rintro (_|d)
    · exact step_of_interlaces hy hb u hi
    · exact u.property.2.2 d

theorem head_prepend {y : Fin (r+1) → ℕ} (hy : StrictMono y) (hb : ∀ i, y i < q+(r+1))
    (u : Paths q r) (hi : interlaces y (head u)) :
    head (prepend hy hb u hi) = y := by
  symm
  apply orderEmbOfFin_unique _ _ hy
  intro i
  change y i ∈ range (q+(r+1)) \ (range (q+(r+1)) \ univ.image y)
  rw [Finset.sdiff_sdiff_eq_self (holes_subset hb)]
  exact mem_image_of_mem _ (mem_univ i)


abbrev Slice (q : ℕ) (y : Fin r → ℕ) := {u : Paths q r // head u = y}

def children (y : Fin (r+1) → ℕ) :=
  Fintype.piFinset (fun i : Fin r => Finset.Ico (y i.castSucc) (y i.succ))

theorem mem_children {y : Fin (r+1) → ℕ} {z : Fin r → ℕ} :
    z ∈ children y ↔ interlaces y z := by
  simp only [children, Fintype.mem_piFinset, mem_Ico, interlaces]

theorem mono_child {y : Fin (r+1) → ℕ} {z : Fin r → ℕ}
    (hy : StrictMono y) (hz : z ∈ children y) : StrictMono z := by
  intro i j hij
  have hij' : i.succ ≤ j.castSucc := show i.val + 1 ≤ j.val from hij
  have h := mem_children.mp hz
  exact (h i).2.trans_le ((hy.monotone hij').trans (h j).1)

theorem bounded_child {y : Fin (r+1) → ℕ} {z : Fin r → ℕ}
    (hb : ∀ i, y i < q+(r+1)) (hz : z ∈ children y) : ∀ i, z i < q+r := by
  intro i
  have hi := (mem_children.mp hz i).2
  have h := hb i.succ
  omega

def split {y : Fin (r+1) → ℕ} (u : Slice q y) :
    Σ z : ↥(children y), Slice q z.val :=
  ⟨⟨head (tail u.val), mem_children.mpr ((congrArg (fun v => interlaces v (head (tail u.val))) u.property).mp (tail_interlaces u.val))⟩,
    tail u.val, rfl⟩

def splitEquiv {y : Fin (r+1) → ℕ} (hy : StrictMono y) (hb : ∀ i, y i < q+(r+1)) :
    Slice q y ≃ Σ z : ↥(children y), Slice q z.val := by
  apply Equiv.ofBijective split
  constructor
  · intro a b he
    have ht := congrArg (fun p : Σ z : ↥(children y), Slice q z.val => p.2.val) he
    change tail a.val = tail b.val at ht
    apply Subtype.ext
    apply Subtype.ext
    funext i
    cases i with
    | zero => rw [← recover_row a.val, ← recover_row b.val, a.property, b.property]
    | succ i => exact congrFun (congrArg Subtype.val ht) i
  · rintro ⟨⟨z,hz⟩,u,hu⟩
    change head u = z at hu
    subst z
    let hu' := mem_children.mp hz
    let v := prepend hy hb u hu'
    refine ⟨⟨v, head_prepend hy hb u hu'⟩, ?_⟩
    rfl

theorem paths_zero_subsingleton (q : ℕ) : Subsingleton (Paths q 0) := by
  constructor
  intro u v
  apply Subtype.ext
  funext i
  have full (w : Paths q 0) : w.val i = range (q-i) := by
    apply eq_of_subset_of_card_le (w.property.1 i)
    rw [card_range, w.property.2.1, Nat.add_zero, min_eq_right (Nat.sub_le ..)]
  rw [full, full]

theorem slice_zero_nonempty (q : ℕ) (y : Fin 0 → ℕ) : Nonempty (Slice q y) := by
  refine ⟨⟨⟨fun i => range (q-i), ?_⟩, ?_⟩⟩
  · refine ⟨fun _ => Subset.rfl, fun d => ?_, fun d => ?_⟩
    · rw [card_range, Nat.add_zero, min_eq_right (Nat.sub_le ..)]
    · exact full_step (q-d)
  · funext i
    exact Fin.elim0 i

theorem slice_card (q : ℕ) {y : Fin r → ℕ} (hy : StrictMono y) (hb : ∀ i, y i < q+r) :
    Nat.card (Slice q y) = gtCount y := by
  induction r with
  | zero =>
    have := paths_zero_subsingleton q
    have := slice_zero_nonempty q y
    rw [Nat.card_unique, gtCount]
  | succ r ih =>
    have := finite_paths q r
    rw [Nat.card_congr (splitEquiv hy hb), Nat.card_sigma, gtCount]
    change _ = ∑ z ∈ children y, gtCount z
    rw [sum_subtype (children y) (p := fun z => z ∈ children y) (fun _ => Iff.rfl)]
    exact sum_congr rfl fun z _ => ih (mono_child hy z.property) (bounded_child hb z.property)

def gapSet (u : Paths q r) : ↥((range (q+r)).powersetCard r) :=
  ⟨gaps u, mem_powersetCard.mpr ⟨sdiff_subset, card_gaps u⟩⟩

def gapList (s : ↥((range (q+r)).powersetCard r)) : Fin r → ℕ :=
  s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2

theorem gapSet_eq_iff (u : Paths q r) (s : ↥((range (q+r)).powersetCard r)) :
    gapSet u = s ↔ head u = gapList s := by
  constructor
  · rintro rfl
    rfl
  · intro he
    apply Subtype.ext
    change gaps u = s.val
    rw [← image_head u, he]
    exact image_orderEmbOfFin_univ s.val _

end Fawzi.B.Holes

namespace Fawzi.B

open Holes

theorem pathRows_card (q r : ℕ) :
    Nat.card {u : ℕ → Finset ℕ // PathRows q (q+r) u} =
      ∑ s : ↥((range (q+r)).powersetCard r),
        gtCount (fun i => s.val.orderEmbOfFin (mem_powersetCard.mp s.property).2 i) := by
  have := finite_paths q r
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (@gapSet q r)), Nat.card_sigma]
  apply sum_congr rfl
  intro s _
  let e : {u : Paths q r // gapSet u = s} ≃ Slice q (gapList s) :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun u => gapSet_eq_iff u s)
  rw [Nat.card_congr e]
  apply slice_card q (y := gapList s) (s.val.orderEmbOfFin _).strictMono
  exact fun i => mem_range.mp ((mem_powersetCard.mp s.property).1 (s.val.orderEmbOfFin_mem _ i))

end Fawzi.B
