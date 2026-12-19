import Fine.Diagonal
import Fine.Spans
import Fine.Solo

namespace Fine.Proof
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
def caps : Array ℕ := #[80402686992,0,0,0,448012275000,518860261880,589456571984,659106165352,727135975216,793468043064,858112856112,921122153464,982555908520,1042527846352,1101085416120,1158310386168,1214284149648,1269078065672,1322753404800,1375371680008,1426989779944,1477654369800,1527408779360,1576295831408,1624349424256,1671604737080,1718095265256,1763855453160,1808848627072,1852952710848,1896175355912,1938590657624,1980251612680,2021206506400,2061496042560,2101154888640,2140216111424,2178707116888,2216654723488,2254125744592,2291106885880,2327562621800,2363518655072,2398994802032,2434000829040,2468553681408,2502671047608,2536364717952,2569646564432,2602541083960,2635050299512,2667163277632,2698885138296,2730218479600,2761176316560,2791765319456,2821988073048,2851874239304,2881425108024,2910627530240,2939489263600,2968012051864,2996203655960,3024067878984,3051633764112,3078899350080,3105845679112,3132479817456,3158806885776,3184834441816,3211132065040,3235929219456,3248871493712,3262835874120,3277161035520,3290764634928,3305092312344,3318693395736,3332657776136,3346622156536,3360777472512,3377269332928,3392375831312,3412682334360,3433442756664,3451844518328,3468516979752,3485116960912,3502723202800,3521908651144,3540765665032,3556785088112,3573692902560,3590390426920,3606648865192,3622695717312,3639636565832,3655655099672,3671478431144,3688000211456,3703850465712,3719485938688,3734685840624,3749290252368,3764356621128,3778881292960,3793724113128,3808184555688,3822711585336,3836846135952,3850637937008,3863263579896,3876399222224,3889629280584,3902704783640,3915945289840,3928455289048,3940436013416,3952916922064,3964785824792,3975975177384,3988612566088,4000015165704,4011169422312,4022254037752,4032556932888,4043433298432,4054299618152,4064834963088,4074243034184,4083888031648,4093864655880,4103755868528,4112704040984,4122651869496,4131921877544,4141123062784,4149829019520,4158626549744,4166988045184,4175235569696,4184110134664,4193018689072,4201605027496,4208777459616,4215239838072,4221286371432,4228623804976,4234860568240,4241105486608,4248004114664,4254889857192,4260917760568,4267220899864,4273696812912,4280448955616,4287579721712,4290633023264,4295118407032,4298770326072,4302079791752,4306433930504,4310938970576,4315317770640,4319731948304,4323588000648,4326560475784,4329451430496,4332285657480,4337073593296,4339664094264,4341944633352,4344943258200,4348778483824,4350636371392,4354181596488,4355571536624,4357266432360,4359754645296,4363697383584,4365296004376,4365542306280,4368247245080,4369613669680,4370182278744,4373177757496,4374251128024,4375248892448,4375310852656,4377021524456,4378453967632,4378581091424,4378548562856,4380167419080,4380558372824,4381264910992,4381227479096,4381219479656,4380611956440,4381289100384,4381682904728]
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

end Fine.Proof
