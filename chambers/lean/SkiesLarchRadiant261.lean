import SkiesLarchGlow261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Trine Coast
variable {w:Data} {a:Price}
def Radiant (z:Coeff×Plane):=Glow (-1) z.1 z.2 ∧ z.1 4≠0 ∧ tr z.1 z.2^2<4*det z.1 z.2
theorem Radiant.near {z:Coeff×Plane} (h:Radiant z):∀ᶠw in 𝓝 z,Radiant w:=by
  have hj:Continuous (fun z:Coeff×Plane=>z.1 4):=by fun_prop
  have ht:Continuous (fun z:Coeff×Plane=>tr z.1 z.2^2-4*det z.1 z.2):=
    (Zeros.tr_continuous.pow 2).sub (continuous_const.mul Zeros.det_continuous)
  filter_upwards [eventually_eventually_nhds.mpr h.1,hj.continuousAt.eventually_ne h.2.1,
    ht.continuousAt.eventually_lt_const (sub_neg.mpr h.2.2)] with t hs hu hg
  exact ⟨hs,hu,sub_neg.mp hg⟩
def Ready (w:Data):=Turns w ∧ Lifted (-1) w ∧ w.f∈U
theorem Radiant.ready (h:Radiant (w.f,w.q)) (hu:w.Roots) (hs:tr w.f w.q<0) (hh:¬circuit w.f):Ready w:=by
  have he:Tests.Forced w.f w.q:=by
    have hk:Continuous (fun g:Coeff=>(g,w.q)):=by fun_prop
    have ht:=Zeros.tr_continuous.continuousAt.eventually_lt_const (show tr (w.f,w.q).1 (w.f,w.q).2<0 from hs)
    filter_upwards [(hk.tendsto w.f).eventually (h.1.and ht)] with z hz he
    obtain ⟨G,hG⟩:=hz.1 he (mul_pos_of_neg_of_neg neg_one_lt_zero hz.2)
    exact ⟨_,hG.orbit,hG.around⟩
  have hr:Turns w:=h.2.2
  have ha:=affine_good hu hr hs.ne
  have hi:=hu.chart.infty.1
  have hn:¬neutral w.f:=(Tame.sink hu hs ((Birch.read_data hu).2.1 ▸ h.2.1)).settles hu hr hs.ne hh he
  refine ⟨hr,raised hu hr neg_one_lt_zero.ne (by simpa using hs.le) (fun e=>(hs.ne e).elim) hn hh,?_⟩
  exact (regular_iff _).mpr (by rintro (h|h|h|h) <;>contradiction)
theorem Floor.strong (h:Floor (Stray v) a v p y):5<Focused.strength p:=by
  rcases h.angle with ht|ht
  · exact h.tree.strong ht h.rise
  have hh:Reaches v p:=by
    apply mem_closure_iff_nhds.mpr
    intro s hs
    obtain ⟨z,hz,hg⟩:=mem_closure_iff_nhds.mp h.near _ ((continuous_fst.tendsto (code p,y)).eventually hs)
    exact ⟨z.1,hz,hg.glow⟩
  obtain ⟨u⟩:=hh.tight (h.tree.cool ht.1 ht.2) h.act.1
  exact u.strong h.zero
theorem Floor.lit (h:Floor (Stray v) a v p y):Radiant (v.pin p):=by
  obtain ⟨w,hw⟩:=h.act.install
  rw [hw.pin_eq]
  exact ⟨shines hw h.zero h.strong,(Birch.read_data hw.h).2.1.trans_ne (h.angle.shear hw),hw.coast.ht⟩
structure Cable (v:Deck) (p:Params):Prop where
  tree:Bank p
  act:Proper v p
  safe:¬circuit (v.rf p)
  lit:Radiant (v.pin p)
end Chambers.Skies.Median.Haven.Larch