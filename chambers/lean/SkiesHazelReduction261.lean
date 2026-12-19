import SkiesHazelLanding261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Hazel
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

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {r u:ℝ}

variable {d:ℝ}

open Holly (Span Vessel Band Touch)
open Ash.March (matchAt)

def valid (v:Deck) (f:Coeff) (b:ℝ) (p:Params):Set (Site×Plane):={w|Ticket v f b (fitP p w.1.1) w.2 w.1.2}
structure Top (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ):Prop extends Band (dock v p) p m where
  area:Area p
  paid:Holly.Charge b p y
  edge:((loadP p,y),m)∈closure (valid v f b p)
  cap:Maximum v f b p

theorem Cloud.edge {g:Params} (h:Cloud v f b p y) (hq:g.q=v.q):
    ((loadP p,y),vertex p)∈closure (valid v f b g):=by
  let G:=fun w:Sycamore.Tile×Plane=>(((w.1.1.1,p.C,w.1.1.2),w.1.2),w.2)
  have he:Continuous G:=by unfold G;fun_prop
  apply mem_closure_iff_frequently.mpr
  intro hh
  obtain ⟨w,hw,hj⟩:=((mem_closure_iff_frequently.mp h.1.edge).and_eventually
    ((he.tendsto ((base p,y),vertex p)).eventually hh)).exists
  apply hj
  change Ticket v f b (fitP g (w.1.1.1,p.C,w.1.1.2)) w.2 w.1.2
  have hf:fitP g (w.1.1.1,p.C,w.1.1.2)=fit p w.1.1:=by
    unfold fitP pack;rw [hq,←h.2.2.2.1];rfl
  rw [hf,Ticket,same v hw.span.sun h.1.span.sun rfl rfl]
  exact ⟨hw,h.2.2.2.1,h.2.2.2.2⟩
theorem Peak.top (h:Peak v f b p y):Top v f b p (vertex p) y:=by
  refine ⟨h.band,h.area,h.paid,?_,h.cap⟩
  have he:Continuous (fun z:Patch=>loadP (form z)):=by unfold loadP Basin.form;dsimp;fun_prop
  have hz:ContinuousAt (fun z:Patch=>vertex (form z)) (code p):=by
    have hn:=h.index.bank.ne'
    simp only [vertex,Params.t,Basin.form];fun_prop (disch:=assumption)
  have hh:=((he.continuousAt.tendsto.comp h.models).prodMk_nhds h.pays).prodMk_nhds (hz.tendsto.comp h.models)
  exact isClosed_closure.mem_of_tendsto hh (Eventually.of_forall fun i=>(h.covers i).edge h.fixed)
theorem reduce (k:∀v f b p y,Top v f b p (vertex p) y→Mark p→grade p=0→False):Last.tally 1 3 1≤4:=by
  have hs {w:Trine.Data} (h:Branch (-1) 1 w):Coast.East w:=by
    by_contra hn
    obtain ⟨v,p,m,hp⟩:=Holly.enter (Coast.as_backing h) hn
    obtain ⟨b,t,hh⟩:=hp.obtain
    obtain ⟨g,y,⟨hl⟩⟩:=maximize hh hn
    exact k _ _ _ _ _ hl.top hl.live hl.flat
  exact singles_bound positive_source positive_sink (fun w z h g=>(hs h).joins (hs g)) negative_sink
end Chambers.Skies.Median.Haven.Hazel