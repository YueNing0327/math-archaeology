import JointEntropy.RectContact

/-! The dimension-ten interval. A real-width proof on the log branch,
then exact integer enclosures on adjoining closed intervals on the
power branch. The certificate proposes bounds only; every comparison,
the shared endpoints, and both ends of the cover are checked by Lean. -/
noncomputable section
open Set JointEntropy
namespace Teichmuller

/-- Decreasing in the width, including the endpoint v = 1. -/
theorem heightFactor_antitone {p : ℝ} (hp : 1 ≤ p) :
    AntitoneOn (heightFactor p) (Ioc (0:ℝ) 1) := by
  intro u hu v hv huv
  have hp₀ := zero_lt_one.trans_le hp
  have hγ : 0 ≤ 1 - 1/p := sub_nonneg.mpr ((div_le_one hp₀).mpr hp)
  have ht := (convexOn_rpow hp).secant_mono
    (mem_Ici.mpr (show (0:ℝ) ≤ 1 by norm_num))
    (mem_Ici.mpr (sub_nonneg.mpr hv.2)) (mem_Ici.mpr (sub_nonneg.mpr hu.2))
    (by linarith only [hv.1]) (by linarith only [hu.1]) (sub_le_sub_left huv 1)
  simp only [Real.one_rpow, sub_right_comm 1 v, sub_right_comm 1 u,
    sub_self, zero_sub, div_neg, ← neg_div, neg_sub] at ht
  have hpos : 0 ≤ (1-(1-v)^p)/v :=
    div_nonneg (sub_nonneg.mpr (Real.rpow_le_one (sub_nonneg.mpr hv.2)
      (sub_le_self _ hv.1.le) hp₀.le)) hv.1.le
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_sub_left huv 1) hγ)
    ht hpos (mul_nonneg hγ (sub_nonneg.mpr hu.2))
  simpa only [heightFactor, div_mul_eq_mul_div, ← mul_div_assoc] using h

private theorem ten_short {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) (h : v ≤ 1/128) :
    heightFactor 6.208 v ≤ rectCap 10 v := by
  have hpow : (2:ℝ)^8 ≤ 2/v := (le_div_iff₀ hv.1).mpr (by linarith)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  exact (heightFactor_le_sub_one (by norm_num) hv).trans
    (le_trans (by linarith only [Real.log_two_gt_d9, hlog]) (log_le_rectCap (by norm_num) hv))

private theorem ten_wide {v : ℝ} (hv : 1/128 < v) :
    rectCap 10 v = 8*((2/v)^(1/(8:ℝ))-1) := by
  have hcut : (2:ℝ)^(2-((10:ℝ)-1)) = 1/128 := by
    rw [show (2:ℝ)-(10-1) = -((7:ℕ):ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  unfold rectCap
  dsimp only
  rw [Nat.cast_ofNat, hcut, ite_eq_right hv.not_ge, show (10:ℝ)-1-1 = 8 by norm_num]

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1024 in
/-- At width 11/100 the separating level is 3.496. -/
theorem ten_upper : R 10 < 6.21 := by
  have hroot : (2/(0.11:ℝ))^(1/(8:ℝ)) < 1 + 3.496/8 := by
    apply lt_of_pow_lt_pow_left₀ 8 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      one_div_mul_cancel (by norm_num : (8:ℝ) ≠ 0), Real.rpow_one]
    norm_num
  have hcap : rectCap 10 0.11 < 3.496 := by
    rw [ten_wide (by norm_num)]
    linarith only [hroot]
  have hbase : (0.89:ℝ)^(6.21:ℝ) < 1 - 3.496 / ((1-1/6.21)*0.89/0.11) := by
    apply lt_of_pow_lt_pow_left₀ 100 (by norm_num)
    rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show (6.21:ℝ)*100 = ((621:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcost : 3.496 < heightFactor 6.21 0.11 := by
    unfold heightFactor
    rw [show (1:ℝ)-0.11 = 0.89 by norm_num, mul_comm,
      ← div_lt_iff₀ (by norm_num : (0:ℝ) < (1-1/6.21)*0.89/0.11)]
    linarith only [hbase]
  by_contra! hle
  have ht := ((rect_iff (by norm_num : 3 ≤ 10) (by norm_num : (1:ℝ) ≤ 6.21)).mpr hle).2
      0.11 (by norm_num)
  exact hcost.not_ge (ht.trans hcap.le)

namespace TenRange

/-- Every coordinate and separating level is encoded in 10⁻⁸ units. -/
def scale : ℕ := 100000000

def cell (l r y : ℕ) : Bool :=
  let c := 651 * (scale-l) * scale
  let d := 776 * l * y
  decide (0 < l ∧ l < scale ∧ l ≤ r ∧ r ≤ scale ∧
    (c-d)^125 * scale^776 ≤ (scale-l)^776 * c^125 ∧
    r*(8*scale+y)^8 ≤ 2*scale*(8*scale)^8)

def cover : ℕ → List (ℕ × ℕ) → Bool
  | l, [] => decide (scale ≤ l)
  | l, (r,y)::xs => cell l r y && cover r xs

private theorem scale_positive : 0 < (scale:ℝ) := by norm_num [scale]

/-- Clear the exponent 776/125. Truncated natural subtraction is safe:
the exact difference is always at most the truncated difference. -/
private theorem clear_power {c d e m : ℕ} (hc : 0 < (c:ℝ)) (hm : 0 < (m:ℝ))
    (h : (c-d)^125 * m^776 ≤ e^776 * c^125) :
    ((c:ℝ)-d)/c ≤ ((e:ℝ)/m)^(6.208:ℝ) := by
  have hcd : (c:ℝ)-d ≤ ((c-d:ℕ):ℝ) := by
    rcases le_total d c with hle | hle
    · rw [Nat.cast_sub hle]
    · exact le_trans (sub_nonpos.mpr (Nat.cast_le.mpr hle)) (by positivity)
  refine (div_le_div_of_nonneg_right hcd hc.le).trans ?_
  apply le_of_pow_le_pow_left₀ (by norm_num : (125:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    show (6.208:ℝ)*125 = (776:ℕ) by norm_num, Real.rpow_natCast, div_pow, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

private theorem left_bound {l y : ℕ} (hl : 0 < l) (hlt : l < scale)
    (h : (651*(scale-l)*scale-776*l*y)^125 * scale^776 ≤
      (scale-l)^776 * (651*(scale-l)*scale)^125) :
    heightFactor 6.208 ((l:ℝ)/scale) ≤ (y:ℝ)/scale := by
  have hlr : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hlt' : 0 < ((scale-l:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
  have hm := scale_positive
  have hC : 0 < ((651*(scale-l)*scale:ℕ):ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    positivity
  have hint := clear_power hC hm h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hint
  have hm' : 1-(l:ℝ)/scale = ((scale-l:ℕ):ℝ)/scale := by
    rw [Nat.cast_sub hlt.le, sub_div, div_self hm.ne']
  rw [heightFactor, hm']
  have hc : 0 < (1-1/(6.208:ℝ)) * (((scale-l:ℕ):ℝ)/scale) / ((l:ℝ)/scale) :=
    div_pos (mul_pos (by norm_num) (div_pos hlt' hm)) (div_pos hlr hm)
  rw [mul_comm, ← le_div_iff₀ hc]
  refine (sub_le_sub_left hint (1:ℝ)).trans_eq ?_
  field_simp
  ring

private theorem right_bound {r y : ℕ} (hr : 0 < r)
    (h : r*(8*scale+y)^8 ≤ 2*scale*(8*scale)^8) :
    1 + (y:ℝ)/scale/8 ≤ (2/((r:ℝ)/scale))^(1/(8:ℝ)) := by
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hm := scale_positive
  apply le_of_pow_le_pow_left₀ (by norm_num : (8:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat,
    one_div_mul_cancel (by norm_num : (8:ℝ) ≠ 0), Real.rpow_one,
    show 1 + (y:ℝ)/scale/8 = (8*scale+y)/(8*scale:ℝ) by field_simp,
    div_pow, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) hr', mul_comm _ (r:ℝ)]
  exact_mod_cast h

private theorem cell_bound {l r y : ℕ} (hc : cell l r y = true) {v : ℝ}
    (hv : v ∈ Ioc (0:ℝ) 1) (hlo : (l:ℝ)/scale ≤ v) (hhi : v ≤ (r:ℝ)/scale) :
    heightFactor 6.208 v ≤ rectCap 10 v := by
  rcases le_or_gt v (1/128) with h | h
  · exact ten_short hv h
  rw [ten_wide h]
  simp only [cell, decide_eq_true_eq] at hc
  obtain ⟨hl,hlt,hlr,_,h₁,h₂⟩ := hc
  have hm := scale_positive
  have hx : (l:ℝ)/scale ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hl) hm, (div_le_one hm).mpr (Nat.cast_le.mpr hlt.le)⟩
  refine (heightFactor_antitone (by norm_num : (1:ℝ) ≤ 6.208) hx hv hlo).trans
    ((left_bound hl hlt h₁).trans ?_)
  have hh := right_bound (hl.trans_le hlr) h₂
  have hmono := Real.rpow_le_rpow (show 0 ≤ 2/((r:ℝ)/scale) by positivity)
    (div_le_div_of_nonneg_left (by norm_num) hv.1 hhi) (by norm_num : (0:ℝ) ≤ 1/8)
  linarith only [hh.trans hmono]

theorem cover_bound {l : ℕ} {xs : List (ℕ × ℕ)} (hc : cover l xs = true)
    {v : ℝ} (hv : v ∈ Ioc (0:ℝ) 1) (hlo : (l:ℝ)/scale ≤ v) :
    heightFactor 6.208 v ≤ rectCap 10 v := by
  induction xs generalizing l with
  | nil =>
    have h : scale ≤ l := of_decide_eq_true hc
    have h₁ : 1 ≤ (l:ℝ)/scale := (one_le_div scale_positive).mpr (Nat.cast_le.mpr h)
    have he := le_antisymm hv.2 (h₁.trans hlo)
    have hlog : 0 ≤ Real.log (2/v) := Real.log_nonneg ((one_le_div hv.1).mpr (by linarith [hv.2]))
    exact le_trans (by simp [heightFactor, he]) (hlog.trans (log_le_rectCap (by norm_num) hv))
  | cons a xs ih =>
    obtain ⟨r,y⟩ := a
    rw [cover, Bool.and_eq_true] at hc
    rcases le_total v ((r:ℝ)/scale) with hu | hu
    · exact cell_bound hc.1 hv hlo hu
    · exact ih hc.2 hu

/-- Each entry is (right endpoint, separating level); the left endpoint
is the preceding right endpoint, starting at 1/128. -/
private def cells : List (ℕ × ℕ) := [
  (3956557,506333477), (5578217,451430706), (6588384,425663822), (7285916,410342313),
  (7799646,400077707), (8195261,392678489), (8510091,387071713), (8767051,382665813),
  (8981040,379106149), (9162193,376166494), (9317658,373695361), (9452628,371587314),
  (9570973,369766615), (9675637,368177370), (9768902,366777421), (9852565,365534335),
  (9928061,364422742), (9996551,363422503), (10058984,362517413), (10116145,361694290),
  (10168686,360942280), (10217157,360252403), (10262022,359617112), (10303678,359030062),
  (10342464,358485842), (10378674,357979845), (10412562,357508086), (10444350,357067131),
  (10474232,356653986), (10502379,356266041), (10528943,355900999), (10554057,355556824),
  (10577840,355231736), (10600398,354924145), (10621827,354632639), (10642213,354355940),
  (10661632,354092905), (10680155,353842526), (10697844,353603860), (10714757,353376088),
  (10730946,353158443), (10746458,352950238), (10761338,352750852), (10775624,352559694),
  (10789354,352376262), (10802561,352200058), (10815276,352030647), (10827528,351867622),
  (10839343,351710605), (10850745,351559252), (10861757,351413251), (10872400,351272300),
  (10882694,351136125), (10892656,351004465), (10902304,350877097), (10911654,350753787),
  (10920720,350634326), (10929516,350518532), (10938055,350406222), (10946349,350297228),
  (10954409,350191392), (10962247,350088573), (10969872,349988614), (10977293,349891398),
  (10984520,349796809), (10991561,349704716), (10998424,349615017), (11005116,349527607),
  (11011644,349442395), (11018016,349359292), (11024237,349278193), (11030314,349199033),
  (11036252,349121723), (11042056,349046198), (11047732,348972392), (11053284,348900229),
  (11058718,348829657), (11064037,348760598), (11069246,348693014), (11074349,348626839),
  (11079349,348562024), (11084250,348498528), (11089056,348436300), (11093770,348375289),
  (11098395,348315456), (11102934,348256763), (11107391,348199170), (11111767,348142627),
  (11116066,348087120), (11120290,348032599), (11124441,347979037), (11128522,347926408),
  (11132535,347874674), (11136482,347823810), (11140366,347773790), (11144188,347724575),
  (11147950,347676152), (11151654,347628495), (11155302,347581580), (11158895,347535380),
  (11162435,347489883), (11165924,347445062), (11169363,347400893), (11172754,347357362),
  (11176098,347314444), (11179396,347272126), (11182650,347230394), (11185860,347189225),
  (11189029,347148617), (11192157,347108532), (11195245,347068970), (11198295,347029918),
  (11201308,346991352), (11204284,346953257), (11207225,346915634), (11210132,346878457),
  (11213005,346841714), (11215846,346805405), (11218655,346769504), (11221433,346734010),
  (11224181,346698912), (11226900,346664196), (11229591,346629850), (11232254,346595861),
  (11234890,346562229), (11237500,346528941), (11240084,346495985), (11242643,346463360),
  (11245178,346431053), (11247690,346399052), (11250179,346367345), (11252645,346335930),
  (11255090,346304809), (11257513,346273955), (11259916,346243382), (11262299,346213064),
  (11264662,346183000), (11267006,346153192), (11269332,346123625), (11271639,346094289),
  (11273929,346065194), (11276202,346036316), (11278458,346007654), (11280698,345979210),
  (11282922,345950969), (11285131,345922932), (11287325,345895087), (11289504,345867433),
  (11291669,345839970), (11293820,345812685), (11295958,345785579), (11298083,345758639),
  (11300195,345731865), (11302295,345705257), (11304383,345678802), (11306459,345652500),
  (11308524,345626351), (11310578,345600343), (11312621,345574475), (11314654,345548747),
  (11316677,345523147), (11318690,345497675), (11320694,345472331), (11322689,345447102),
  (11324675,345421988), (11326652,345396989), (11328621,345372105), (11330582,345347324),
  (11332536,345322645), (11334482,345298056), (11336421,345273569), (11338353,345249172),
  (11340279,345224865), (11342198,345200634), (11344111,345176494), (11346018,345152431),
  (11347920,345128445), (11349816,345104523), (11351707,345080678), (11353593,345056898),
  (11355475,345033183), (11357352,345009519), (11359225,344985920), (11361094,344962373),
  (11362959,344938877), (11364821,344915433), (11366680,344892029), (11368536,344868664),
  (11370389,344845338), (11372239,344822051), (11374087,344798804), (11375933,344775583),
  (11377777,344752389), (11379619,344729222), (11381459,344706081), (11383298,344682967),
  (11385136,344659867), (11386973,344636781), (11388809,344613710), (11390645,344590652),
  (11392481,344567596), (11394317,344544541), (11396153,344521488), (11397989,344498436),
  (11399826,344475386), (11401664,344452325), (11403503,344429252), (11405343,344406169),
  (11407184,344383075), (11409027,344359969), (11410872,344336840), (11412719,344313688),
  (11414568,344290512), (11416420,344267312), (11418275,344244076), (11420133,344220805),
  (11421994,344197497), (11423858,344174153), (11425726,344150773), (11427598,344127344),
  (11429474,344103867), (11431354,344080341), (11433239,344056766), (11435129,344033131),
  (11437024,344009434), (11438924,343985676), (11440830,343961858), (11442741,343937965),
  (11444658,343914012), (11446582,343889985), (11448512,343865872), (11450449,343841685),
  (11452393,343817413), (11454344,343793054), (11456303,343768609), (11458270,343744066),
  (11460245,343719424), (11462228,343694684), (11464220,343669846), (11466221,343644896),
  (11468231,343619836), (11470251,343594664), (11472281,343569369), (11474321,343543951),
  (11476371,343518410), (11478432,343492745), (11480504,343466944), (11482588,343441008),
  (11484683,343414923), (11486790,343388703), (11488910,343362334), (11491043,343335805),
  (11493189,343309114), (11495349,343282264), (11497522,343255240), (11499710,343228056),
  (11501913,343200686), (11504131,343173131), (11506364,343145390), (11508613,343117464),
  (11510879,343089340), (11513161,343061006), (11515461,343032474), (11517778,343003720),
  (11520114,342974755), (11522468,342945555), (11524842,342916133), (11527235,342886463),
  (11529649,342856558), (11532083,342826394), (11534539,342795982), (11537017,342765298),
  (11539517,342734342), (11542040,342703113), (11544587,342671601), (11547158,342639791),
  (11549754,342607685), (11552376,342575269), (11555024,342542532), (11557699,342509473),
  (11560402,342476081), (11563134,342442342), (11565895,342408245), (11568686,342373789),
  (11571508,342338962), (11574362,342303751), (11577248,342268145), (11580168,342232144),
  (11583122,342195722), (11586112,342158880), (11589138,342121593), (11592201,342083861),
  (11595303,342045672), (11598444,342007001), (11601626,341967848), (11604850,341928189),
  (11608117,341888010), (11611428,341847301), (11614785,341806048), (11618188,341764227),
  (11621640,341721838), (11625141,341678844), (11628694,341635245), (11632299,341591004),
  (11635959,341546121), (11639675,341500560), (11643448,341454307), (11647281,341407351),
  (11651175,341359656), (11655133,341311207), (11659156,341261970), (11663246,341211931),
  (11667406,341161066), (11671638,341109338), (11675944,341056722), (11680327,341003195),
  (11684789,340948719), (11689333,340893270), (11693962,340836812), (11698678,340779306),
  (11703485,340720729), (11708386,340661033), (11713384,340600179), (11718483,340538133),
  (11723686,340474843), (11728998,340410275), (11734422,340344367), (11739963,340277081),
  (11745624,340208358), (11751411,340138161), (11757329,340066416), (11763382,339993062),
  (11769576,339918051), (11775917,339841310), (11782411,339762765), (11789064,339682343),
  (11795882,339599972), (11802873,339515578), (11810044,339429064), (11817404,339340344),
  (11824960,339249311), (11832721,339155878), (11840697,339059936), (11848897,338961365),
  (11857332,338860054), (11866014,338755871), (11874954,338648670), (11884165,338538319),
  (11893660,338424659), (11903454,338307534), (11913562,338186762), (11924001,338062163),
  (11934788,337933531), (11945942,337800662), (11957484,337663326), (11969435,337521270),
  (11981819,337374242), (11994661,337221954), (12007989,337064105), (12021832,336900359),
  (12036222,336730368), (12051193,336553750), (12066783,336370098), (12083033,336178956),
  (12099987,335979836), (12117693,335772214), (12136205,335555517), (12155581,335329102),
  (12175884,335092281), (12197185,334844306), (12219561,334584336), (12243098,334311460),
  (12267890,334024661), (12294043,333722831), (12321674,333404723), (12350915,333068961),
  (12381913,332713996), (12414833,332338110), (12449862,331939374), (12487212,331515609),
  (12527123,331064352), (12569871,330582821), (12615771,330067826), (12665187,329515735),
  (12718540,328922369), (12776321,328282909), (12839105,327591757), (12907570,326842383),
  (12982522,326027124), (13064924,325136914), (13155938,324160980), (13256978,323086398),
  (13369781,321897548), (13496503,320575379), (13639855,319096441), (13803288,317431514),
  (13991262,315543795), (14209635,313386286), (14466253,310898110), (14771848,307999033),
  (15141472,304581395), (15596854,300497619), (16170455,295540546), (16912775,289411304),
  (17906347,281665206), (19294476,271617043), (21345547,258169707), (24612861,239497555),
  (30385303,212478450), (42143441,171913214), (70534125,111315644), (100000000,35028281)
]

set_option maxRecDepth 8192 in
private theorem cover_checked : cover 781250 cells = true := by
  decide +kernel

theorem ten_test : RectTest 10 6.208 := by
  refine ⟨by norm_num, fun v hv => ?_⟩
  rcases le_total v (1/128) with h | h
  · exact ten_short hv h
  · exact cover_bound cover_checked hv ((by norm_num [scale] : (781250:ℝ)/scale ≤ 1/128).trans h)

end TenRange

theorem ten_range : R 10 ∈ Set.Icc (6.208:ℝ) 6.21 :=
  ⟨(rect_greatest (by norm_num : 3 ≤ 10)).2 TenRange.ten_test, ten_upper.le⟩

end Teichmuller

