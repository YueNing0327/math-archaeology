import JointEntropy.PentCreditSegments

noncomputable section
namespace JointEntropy.PentCredit
open Set Five
set_option maxHeartbeats 800000

open JointEntropy.Grid MeasureTheory
variable {p h a t z : ℝ}
variable {x w b : ℝ} {f g : ℝ → ℝ → ℝ}
def plane (b w : ℝ) (f : ℝ → ℝ → ℝ) := ∫ x in posI b, ∫ z in posI w, f x z
structure Nice (b w : ℝ) (f : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  bd : ∀ x ∈ posI b, ∀ z ∈ posI w, f x z ∈ Icc (0:ℝ) 1
theorem Nice.int (n : Nice b w f) : Integrable (Function.uncurry f) ((mu b).prod (mu w)) := by
  refine (integrable_const (μ := (mu b).prod (mu w)) (1:ℝ)).mono' n.meas.aestronglyMeasurable ?_
  rw [mu,mu,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with y hy
  have hb := n.bd y.1 hy.1 y.2 hy.2
  exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2)
theorem Nice.line (n : Nice b w f) (hx : x ∈ posI b) : IntegrableOn (f x) (posI w) := by
  refine (integrable_const (μ := mu w) (1:ℝ)).mono'
    (n.meas.comp (measurable_const (a := x) |>.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hb := n.bd x hx z hz
  exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg hb.1).trans_le hb.2)
theorem Nice.swap (n : Nice b w f) : plane b w f = plane w b (fun z x => f x z) :=
  integral_integral_swap n.int
theorem Nice.sub (n : Nice b w f) (m : Nice b w g) :
    plane b w (fun x z => f x z-g x z) = plane b w f - plane b w g := by
  change _ = (∫ x in posI b, ∫ z in posI w, f x z) - (∫ x in posI b, ∫ z in posI w, g x z)
  have hi : Integrable (fun x => ∫ z in posI w, f x z) (mu b) := n.int.integral_prod_left
  have hj : Integrable (fun x => ∫ z in posI w, g x z) (mu b) := m.int.integral_prod_left
  rw [←integral_sub hi hj]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hx => integral_sub (n.line hx) (m.line hx)
theorem Nice.mono (n : Nice b w f) (m : Nice b w g)
    (h : ∀ x ∈ posI b, ∀ z ∈ posI w, f x z ≤ g x z) : plane b w f ≤ plane b w g := by
  exact setIntegral_mono_on n.int.integral_prod_left m.int.integral_prod_left measurableSet_Ioo
    fun x hx => setIntegral_mono_on (n.line hx) (m.line hx) measurableSet_Ioo (h x hx)
theorem Nice.short (n : Nice b w f) {c d : ℝ} (hc : c ≤ b) (hd : d ≤ w) : Nice c d f :=
  ⟨n.meas,fun x hx z hz => n.bd x ⟨hx.1,hx.2.trans_le hc⟩ z ⟨hz.1,hz.2.trans_le hd⟩⟩
theorem Nice.restrict (n : Nice b w f) {c d : ℝ} (hc : c ≤ b) (hd : d ≤ w) :
    plane c d f ≤ plane b w f := by
  have he (b w : ℝ) (hn : Nice b w f) : plane b w f =
      ∫ y in posI b ×ˢ posI w, Function.uncurry f y ∂(volume.prod volume) := by
    have ht := integral_prod _ hn.int
    rw [show (mu b).prod (mu w) = _ from Measure.prod_restrict (μ := volume) (ν := volume) (posI b) (posI w)] at ht
    exact ht.symm
  rw [he c d (n.short hc hd),he b w n]
  have hi := n.int; rw [mu,mu,Measure.prod_restrict] at hi
  refine setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall fun y hy =>
    ⟨⟨hy.1.1,hy.1.2.trans_le hc⟩,⟨hy.2.1,hy.2.2.trans_le hd⟩⟩)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with y hy
  exact (n.bd y.1 hy.1 y.2 hy.2).1
theorem ord_nice (p b w : ℝ) : Nice b w (ordinary p) := by
  constructor
  · unfold Function.uncurry ordinary; fun_prop
  intro x hx z hz
  have hx0 := hx.1; have hz0 := hz.1
  exact ⟨by unfold ordinary; positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩
theorem marg_point (r : Range p) (hx : x ∈ posI 1) (ha : 0 ≤ a) : marg p a x ∈ Icc (0:ℝ) 1 := by
  have hx0 := hx.1
  have hp := zero_lt_one.trans r.one
  unfold marg
  have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx0 p) (le_add_of_nonneg_left ha) (neg_nonpos.mpr (gamma_pos r.one).le)
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hx0.le p)).trans ?_⟩
  rw [← Real.rpow_mul hx0.le,← Real.rpow_add hx0,mul_neg p,r.pg,show p+-(p-3+2)=1 by ring,Real.rpow_one]
  exact hx.2.le
theorem marg_nice (r : Range p) (w : ℝ) : Nice 1 w (fun x z => marg p (z^p) x) := by
  constructor
  · unfold Function.uncurry marg; fun_prop
  exact fun x hx z hz => marg_point r hx (Real.rpow_nonneg hz.1.le _)
end JointEntropy.PentCredit
