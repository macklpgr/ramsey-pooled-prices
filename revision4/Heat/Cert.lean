import Heat.Diagonal
import Heat.Spans
import Fine.Solo

namespace Heat.Proof
open Subthree.Grid
open Overlaps.Cert (S)
set_option maxRecDepth 20000
structure Offer where
  o : Design
  l : Row
  r : Row

def outer (a : Outer) : Offer := ⟨a.o,a.z,a.z⟩
def ofSpan (a : Span) : Offer := ⟨a.o,a.lo,a.hi⟩
def choices (b : Block) : List Offer :=
  outer b.red :: (match b.lane with
    | .low _ => []
    | .high a ss => outer a :: ss.map ofSpan)
def offers := Table.rows.flatMap choices ++ (FineSolo.extendedOffers.map outer ++ newSpans.map ofSpan)
def get (j : ℕ) : Offer := offers.getD j (outer Table.block4.red)
def validRow (o : Design) (z : Row) : Bool :=
  decide (0 < z.p ∧ z.p < S ∧ 0 < z.q ∧ z.q < S) &&
    Subthree.indices.all (z.rates.supports o.u)
def valid (a : Offer) := a.o.ok && validRow a.o a.l && validRow a.o a.r

structure Point where
  m : ℕ
  n : ℕ
  b : ℕ
  e : ℕ
def Point.t (p : Point) := p.m + p.n
def Point.avg (p : Point) (a b : ℕ) := p.m*a + p.n*b
def Point.A (p : Point) (a : Offer) := p.avg a.l.rates.a a.r.rates.a
def Point.C (p : Point) (a : Offer) := p.avg a.l.rates.c a.r.rates.c
def heightN (j : ℕ) := if j=0 ∨ j=3200 then 80402686992 else value j
-- A shorter list of upper bounds dominates every ordinate.
def coarse : List ℕ := 0 :: 3200 :: (List.range' 4 393).map (8 * ·)
def caps : Array ℕ := #[80402686992,0,0,0,448012275001,518312598342,589028401580,658705832539,726786953722,793162676567,857856953627,920911326849,982387292095,1042299778807,1100797670312,1157951453683,1213861954966,1268623492264,1322231353145,1374823834575,1426396559371,1477049628319,1526795983660,1575693190421,1623753638292,1670918632311,1717352628806,1762923293008,1807816196905,1851923295515,1895150503370,1937562565012,1979222729492,2020172405391,2060379383690,2099963105839,2138952628081,2177375922606,2215260050946,2252684239048,2289604334562,2325999228810,2361897944449,2397337402228,2432299922209,2466798421075,2500867678275,2534514807810,2567761351451,2600621450101,2633087665615,2665155800767,2696869547936,2728208953281,2759171221755,2789794251693,2820068196611,2849998345321,2879598966103,2908849380594,2937758089631,2966328397578,2985089314561,3004945420111,3024435135290,3043978080465,3063529524641,3082900761581,3102332114124,3121430137950,3141612828537,3162779381973,3184776751421,3205367767622,3226184816461,3247119243638,3267479090010,3287990494522,3307989800316,3328046824832,3347632377900,3367622553449,3386590924142,3405712990955,3425269279847,3443465001143,3462257578671,3480962855534,3499366481551,3516235168881,3532957574841,3550160488545,3566567380751,3583858449579,3599291057275,3615233568629,3631679615416,3648337758006,3665588686350,3681240595246,3696013696211,3711263599518,3727700127353,3743432908259,3756074836545,3770462451113,3785535889767,3800404919924,3815136086768,3829513302208,3842052359599,3855341860187,3868931155088,3881795722903,3894919433887,3908097980869,3921292206116,3934716950767,3947400549598,3960399047176,3973334246816,3985697387973,3997635158573,4009150768337,4019298340679,4030506182970,4041260435961,4052642454490,4061634798323,4071081179449,4080525074618,4090340645819,4099364966186,4106395501523,4113256745452,4120277291820,4128095085148,4136756700817,4145338312385,4154390309380,4161997828310,4167914182493,4174905091262,4182037881404,4188466194439,4195581806483,4202273619236,4208379820077,4215221947902,4221464005460,4227281019425,4233455290723,4239192585847,4244740499996,4250304446838,4255429935058,4261052365370,4266369432216,4271097527684,4276281977960,4280891321969,4285766847757,4290314837412,4294684411193,4298928306564,4303067962045,4307170076751,4311284920847,4315438543028,4319355514412,4322718136997,4326221079381,4329513521100,4332731526870,4335627797865,4338677995441,4341304423429,4344128857835,4347011598595,4349717545297,4351852952642,4354397941576,4356499884191,4358378162871,4360182894505,4361818995746,4363355640550,4364670357402,4366069888581,4367489822117,4368821190925,4369212315459,4368870768290,4368841102569,4368841219347,4368725528657,4368591938233,4368535021788,4368440561641,4368415187548,4368409658989]
def ceiling (j : ℕ) := caps[(min j (3200-j))/8]?.getD 0
def knots := coarse.map fun j => (j,ceiling j)
def left (j : ℕ) := if j < 32 then 0 else if j ≥ 3168 then 3168 else 8*(j/8)
def right (j : ℕ) := if j < 32 then 32 else if j ≥ 3168 then 3200 else 8*(j/8)+8
def brackets (j : ℕ) := decide (left j ∈ coarse ∧ right j ∈ coarse ∧
  left j ≤ j ∧ j ≤ right j ∧ left j < right j ∧ right j ≤ 3200 ∧
  (right j-left j) * heightN j ≤
    (right j-j) * ceiling (left j) + (j-left j) * ceiling (right j))
theorem bracketed : indices.all brackets = true := by native_decide


def supportTest (w a b t : ℕ) (z : ℕ × ℕ) :=
  decide (3200*z.2*w*t ≤ 8*S*(z.1*a+(3200-z.1)*b*t))
def budget (p : Point) (a : Offer) (i : ℕ) :=
  decide (i ≤ 3200 ∧
   8*S*((3200-i)*(p.A a+p.e*p.t)+i*(p.C a+p.b*p.t)) <
       3200*(S+a.o.w+a.o.u)*heightN i*p.t)
def Point.ok (p : Point) (a : Offer) (d i : ℕ) :=
  decide (0 < p.t ∧ p.avg a.l.p a.r.p < d*p.t ∧
         (a.o.u = 0 ∨ p.avg a.l.q a.r.q + d*p.t < S*p.t)) &&
  knots.all (supportTest S (p.A a) p.b p.t) &&
  knots.all (supportTest a.o.u (p.C a) p.e p.t) &&
  budget p a i && budget p a (i+1)

structure Piece where
  idx : ℕ
  flip : Bool
  stop : ℕ
  l : Point
  r : Point

def orient (b : Bool) (d : ℕ) := if b then S-d else d
def axis (b : Bool) (i : ℕ) := if b then 3199-i else i
def Piece.ok (z : Piece) (start i : ℕ) :=
  decide (start < z.stop ∧ z.stop ≤ S ∧ z.idx < offers.length) &&
  z.l.ok (get z.idx) (orient z.flip start) (axis z.flip i) &&
  z.r.ok (get z.idx) (orient z.flip z.stop) (axis z.flip i)
def chain (i : ℕ) : ℕ → List Piece → Bool
  | d, [] => decide (d=S)
  | d, a::as => a.ok d i && chain i a.stop as

structure Strip where
  i : ℕ
  start : ℕ
  cap : ℕ
  pieces : List Piece
def Strip.ok (z : Strip) :=
  decide (32 ≤ z.i ∧ z.i < 1600 ∧ z.start < S) &&
  Overlaps.Cert.upper S (S-z.start) z.cap &&
  decide (8*z.cap + (3200-z.i)*heightN z.i <
      heightN z.i+(3200-z.i)*heightN (z.i+1)) &&
  chain z.i z.start z.pieces

end Heat.Proof
