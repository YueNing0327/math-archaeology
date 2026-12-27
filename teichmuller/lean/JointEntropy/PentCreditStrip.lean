import JointEntropy.PentCreditCheck

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Cert
structure Band where
  bot : Pair
  top : Pair
  mid : Pair
  cross : Pair
def fi (z v d k a : I) := (z-a/k).cap ((v-q 1001*(a/k))/d)
def bi (z v d k : I) := k*((v-d*z)/(q 1001-d))
def inside (l u c : I) (test : Bool) := c.le l || u.le c || test
def bandTest (x t j z v d k l u : I) (h : Band) :=
  let E := fun a => edgeTest x t j (fi z v d k a) a
  let m := bi z v d k
  E l h.bot && E u h.top && inside l u m (E m h.mid) && inside l u (t*j) (E (t*j) h.cross)
variable {γ X τ J Z V D₁ K L U : ℝ} {x t j z v d k l u : I}
theorem inside_ok {a : I} {A : ℝ} {b : Bool} (hl : l.Holds L) (hu : u.Holds U) (ha : a.Holds A)
    (h : inside l u a b = true) (h1 : L < A) (h2 : A < U) : b = true := by
  simp only [inside,Bool.or_eq_true] at h
  exact h.resolve_left (fun he => he.elim (fun e => h1.not_ge (ha.le hl e)) (fun e => h2.not_ge (hu.le ha e)))
theorem band_ok (hg : γ ∈ Icc (0.873:ℝ) 0.894) (r : Rate γ X τ)
    (hx : x.Holds X) (ht : t.Holds τ) (hj : j.Holds J) (hz : z.Holds Z) (hv : v.Holds V)
    (hd : d.Holds D₁) (hk : k.Holds K) (hl : l.Holds L) (hu : u.Holds U)
    {h : Band} (hh : bandTest x t j z v d k l u h = true) : Strip γ X τ J Z V D₁ K L U := by
  have aux {a : I} {A : ℝ} (ha : a.Holds A) {e : Pair} (he : edgeTest x t j (fi z v d k a) a e = true) :
      Edge γ X τ J (F Z V D₁ K A) A := edge_ok hg r hx ht hj
        ((hz.sub (ha.div hk)).cap ((hv.sub (c1001.mul (ha.div hk))).div hd)) ha he
  have hm : (bi z v d k).Holds (bend Z V D₁ K) := hk.mul ((hv.sub (hd.mul hz)).div (c1001.sub hd))
  simp only [bandTest,Bool.and_eq_true] at hh
  exact ⟨aux hl hh.1.1.1,aux hu hh.1.1.2,fun h i => aux hm (inside_ok hl hu hm hh.1.2 h i),
    fun h i => aux (ht.mul hj) (inside_ok hl hu (ht.mul hj) hh.2 h i)⟩
structure Leaf where
  first : Pair
  second : Pair
  third : Band
  fourth : Band
def rowsTest (x t j z v : I) (strong : Bool) (h : Leaf) :=
  edgeTest x t j (q 0) (q 850*z.cap v) h.first &&
  (!strong || edgeTest x t j (q 0) (q 883*z.cap (v/q 790)) h.second) &&
  bandTest x t j z v (q 360) (q 882) (q 0) (q 882*q 250/q 641*z.cap (v/q 610)) h.third &&
  bandTest x t j z v (q 118) (q 883) (q 492*z.cap (v/q 610)) (q 672*z.cap (v/q 790)) h.fourth
theorem rows_ok (hg : γ ∈ Icc (0.873:ℝ) 0.894) (r : Rate γ X τ)
    (hx : x.Holds X) (ht : t.Holds τ) (hj : j.Holds J) (hz : z.Holds Z) (hv : v.Holds V)
    {strong : Bool} {h : Leaf} (hh : rowsTest x t j z v strong h = true) : Rows γ X τ J Z V (strong = true) := by
  simp only [rowsTest,Bool.and_eq_true] at hh
  refine ⟨edge_ok hg r hx ht hj c0 (c850.mul (hz.cap hv)) hh.1.1.1,?_,
    band_ok hg r hx ht hj hz hv c360 c882 c0 (((c882.mul c250).div c641).mul (hz.cap (hv.div c610))) hh.1.2,
    band_ok hg r hx ht hj hz hv c118 c883 (c492.mul (hz.cap (hv.div c610)))
      (c672.mul (hz.cap (hv.div c790))) hh.2⟩
  intro he; subst strong
  exact edge_ok hg r hx ht hj c0 (c883.mul (hz.cap (hv.div c790))) hh.1.1.2
end JointEntropy.PentCredit
