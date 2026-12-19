import SkiesSycamoreBill261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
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
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}
structure Pass (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ):Prop extends Twin p m where
  fixed:v.fit p
  high:0<v.L p
  bill:Paid b p y
  same:JoinedIn U f (Ash.out (model p))
def tile (v:Deck) (f:Coeff) (b:ℝ) (p:Params):Set Tile:={z|z.1.1≤p.A ∧ ∃m,Pass v f b (fit p z.1) m z.2}
theorem compact_tile (v:Deck) (f:Coeff) (b:ℝ) (p:Params):IsCompact (closure (tile v f b p)):=by
  have hk:=(compact_field p).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro t ⟨ha,m,hm⟩
  exact ⟨subset_closure ⟨ha,hm.a,hm.opens,hm.q,hm.C⟩,Ioo_subset_Icc_self hm.bill.1⟩
def Minimum (v:Deck) (f:Coeff) (b:ℝ) (p:Params):=∀g m y,Pass v f b g m y→p.A≤g.A
theorem match_fit {g:Params} (hv:v.fit p) (hg:v.fit g):fit p (base g)=g:=by
  unfold fit base;rw [←hv.1,←hv.2,hg.1,hg.2]
theorem minimize (h:Pass v f b p m y):
    ∃z∈closure (tile v f b p),Minimum v f b (fit p z.1):=by
  have ha:(base p,y)∈closure (tile v f b p):=subset_closure ⟨le_rfl,m,h⟩
  obtain ⟨u,hu,he⟩:=(compact_tile v f b p).exists_isMinOn ⟨_,ha⟩ continuous_fst.fst.continuousOn
  refine ⟨u,hu,fun g x t hg=>?_⟩
  rcases le_total g.A p.A with hf|hf
  · have hh:(base g,t)∈tile v f b p:=by
      refine ⟨hf,x,?_⟩;rw [match_fit h.fixed hg.fixed];exact hg
    exact he (subset_closure hh)
  exact (he ha).trans hf
structure Sequence (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ) where
  marks:ℕ→Plane
  data:ℕ→Tile
  valid:∀n,Pass v f b (fit p (data n).1) (marks n) (data n).2
  point:Tendsto marks atTop (𝓝 m)
  lands:Tendsto data atTop (𝓝 (base p,y))
  index:Index p
theorem locate (h:Pass v f b p m y):
    ∃g z t,Minimum v f b g∧Nonempty (Sequence v f b g z t):=by
  obtain ⟨z,hz,hm⟩:=minimize h
  obtain ⟨x,hx,ht⟩:=mem_closure_iff_seq_limit.mp hz
  choose r hr using fun n=>(hx n).2
  have hg:=Area.survives h.a.toIndex ht.fst_nhds (fun n=>(hr n).a)
  obtain ⟨a,φ,hφ,ha⟩:=mark_sequence hg ((fit_cont p).continuousAt.tendsto.comp ht.fst_nhds) (fun n=>(hr n).zero)
  exact ⟨fit p z.1,a,z.2,hm,⟨⟨r∘φ,x∘φ,fun n=>hr (φ n),ha,ht.comp hφ.tendsto_atTop,hg.toIndex⟩⟩⟩
theorem opening {w:Trine.Data} (hx:Backing 2 1 w) (hm:Coast.Gust.Bay w):
    ∃v p m b y,v.left<0∧Pass v w.f b p m y:=by
  obtain ⟨r,h,hg,ha⟩:=hm
  obtain ⟨k⟩:=Ash.route h hg
  have hp:=k.arrives (Ash.on_side hx)
  have he:=usable h.row h.Cneg h.head (ha.theta.trans ha.back)
  obtain ⟨b,y,hb⟩:=buy ha h.incl he
  obtain ⟨s,hs,hu⟩:=h.balance
  rw [hg,neg_one_mul] at hu
  have hw:w.m<0:=neg_pos.mp (hu.symm.trans_gt (mul_pos ha.theta hs))
  exact ⟨h.deck,h.par,h.val w.q,b,y,neg_of_mul_neg_left ((h.initial_shear hg).trans_lt hw) (h.initial_pos hg).le,
    ⟨⟨ha,h.incl,h.Cneg,h.zero hx.1.h.zn.2.1,h.top,he⟩,hp.1⟩,h.initial_fit hg,h.initial_pos hg,hb,hp.2⟩
end Chambers.Skies.Median.Haven.Sycamore