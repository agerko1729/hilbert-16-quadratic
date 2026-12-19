import SkiesWillowStrong261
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

theorem limits (h:Holly.Ticket v f b p m y) (hn:¬Holly.Aim f):
    ∃g t,Holly.Top v f b g (vertex g) t∧Mark g∧grade g=0∧p.A≤g.A:=by
  obtain ⟨l,z,hz,_⟩:=h.block hn
  obtain ⟨r,n,t,hm,⟨hs⟩⟩:=Holly.locate hz hn
  have hu:Holly.Top v f b r n t:=⟨hs.band,hs.area,hs.paid,hs.edge,hm⟩
  rcases hs.fork with ⟨hr,he,hg⟩|⟨x,hx,hl⟩
  · exact ⟨r,t,he ▸ hu,hr,hg,hm _ _ _ h⟩
  exact (Willow.strong hu hx hl).elim

abbrev Data:=ℝ×Base
abbrev Site:=Data×ℝ
def loadP (p:Params):Data:=(p.A,p.C,p.e,p.j)
def pack (p:Params) (z:Data):Patch:=((p.q,z.2.1),z.1,z.2.2)
def fitP (p:Params) (z:Data):Params:=form (pack p z)
def dock (v:Deck) (p:Params):=matchAt v (code p)
def score (p:Params):= -p.C*p.A
def Ticket (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (m:Plane) (y:ℝ):=
    Holly.Ticket (dock v p) f b p m y ∧ p.q=v.q∧(v.C/v.B^2)≤p.C
def Cloud (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (y:ℝ):=
    Holly.Top (dock v p) f b p (vertex p) y∧Mark p∧grade p=0∧p.q=v.q∧(v.C/v.B^2)≤p.C
theorem same (v:Deck) {g:Params} (hp:Sun p) (hg:Sun g) (he:p.q=g.q) (hd:p.C=g.C):dock v p=dock v g:=by
  unfold dock matchAt
  rw [dite_eq_left (show Sun (form (code p)) from hp),dite_eq_left (show Sun (form (code g)) from hg)]
  unfold Ash.March.fitted Ash.March.num Ash.March.fac Ash.March.root code
  congr 1
  all_goals simp [he,hd]
theorem Ticket.top (h:Ticket v f b p m y) (hn:¬Holly.Aim f):∃g t,Cloud v f b g t∧score p≤score g:=by
  obtain ⟨g,t,ht,hm,he,hb⟩:=limits h.1 hn
  have hq:=ht.go.1.symm.trans h.1.go.1
  have hc:=ht.go.2.symm.trans h.1.go.2
  rw [←same v ht.span.sun h.1.span.sun hq hc] at ht
  refine ⟨g,t,⟨ht,hm,he,hq.trans h.2.1,hc ▸ h.2.2⟩,?_⟩
  unfold score;rw [hc];exact mul_le_mul_of_nonneg_left hb (neg_pos.mpr h.1.span.C).le
end Chambers.Skies.Median.Haven.Hazel