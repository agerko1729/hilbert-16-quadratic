import SkiesHollyWall261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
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

variable {a r u:ℝ}

variable {d:ℝ}

open Sycamore (Tile match_fit)

def cloud (v:Deck) (f:Coeff) (b:ℝ) (p:Params):Set Tile:={z|∃m,Wall v f b (fit p z.1) m z.2}
theorem compact_cloud (v:Deck) (f:Coeff) (b:ℝ) (p:Params):IsCompact (closure (cloud v f b p)):=by
  let g:Params:={p with A:=ChamberSplitBound.cutoff p.q p.θ}
  have hk:=(Sycamore.compact_field g).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hk.isClosed
  rintro t ⟨m,hm⟩
  exact ⟨subset_closure ⟨hm.bound.le,hm.area,hm.span.opens,hm.span.q,hm.span.C⟩,Ioo_subset_Icc_self hm.paid.1⟩
def Maximum (v:Deck) (f:Coeff) (b:ℝ) (p:Params):=∀g m y,Ticket v f b g m y→g.A≤p.A
theorem maximize (h:Wall v f b p m y) (hn:¬Aim f):
    ∃z∈closure (cloud v f b p),Maximum v f b (fit p z.1):=by
  have ha:(base p,y)∈closure (cloud v f b p):=subset_closure ⟨m,h⟩
  obtain ⟨u,hu,he⟩:=(compact_cloud v f b p).exists_isMaxOn ⟨_,ha⟩ continuous_fst.fst.continuousOn
  refine ⟨u,hu,fun g x t hg=>?_⟩
  obtain ⟨r,z,hz,hA⟩:=hg.block hn
  have hh:(base r,t)∈cloud v f b p:=by refine ⟨z,?_⟩;rw [match_fit h.go hz.go];exact hz
  rw [←hA];exact he (subset_closure hh)
structure Series (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ) where
  marks:ℕ→Plane
  data:ℕ→Tile
  valid:∀n,Wall v f b (fit p (data n).1) (marks n) (data n).2
  point:Tendsto marks atTop (𝓝 m)
  lands:Tendsto data atTop (𝓝 (base p,y))
  index:Index p
theorem locate (h:Wall v f b p m y) (hn:¬Aim f):
    ∃g z t,Maximum v f b g∧Nonempty (Series v f b g z t):=by
  obtain ⟨z,hz,hm⟩:=maximize h hn
  obtain ⟨x,hx,ht⟩:=mem_closure_iff_seq_limit.mp hz
  choose r hr using fun n=>hx n
  have hg:=Area.survives h.area.toIndex ht.fst_nhds (fun n=>(hr n).area)
  obtain ⟨a,φ,hφ,ha⟩:=mark_sequence hg ((fit_cont p).continuousAt.tendsto.comp ht.fst_nhds) (fun n=>(hr n).zero)
  exact ⟨fit p z.1,a,z.2,hm,⟨⟨r∘φ,x∘φ,fun n=>hr (φ n),ha,ht.comp hφ.tendsto_atTop,hg.toIndex⟩⟩⟩

end Chambers.Skies.Median.Haven.Holly