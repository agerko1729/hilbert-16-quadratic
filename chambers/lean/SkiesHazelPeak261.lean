import SkiesHazelCompact261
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

def Maximum (v:Deck) (f:Coeff) (b:ℝ) (p:Params):=∀g m t,Ticket v f b g m t→score g≤score p
structure Peak (v:Deck) (f:Coeff) (b:ℝ) (p:Params) (y:ℝ) where
  field:ℕ→Params
  mark:ℕ→ℝ
  covers:∀i,Cloud v f b (field i) (mark i)
  models:Tendsto (fun i=>code (field i)) atTop (𝓝 (code p))
  pays:Tendsto mark atTop (𝓝 y)
  value:0<score p
  cap:Maximum v f b p
  index:Index p

theorem maximize (h:Holly.Ticket v f b p m y) (hn:¬Holly.Aim f):∃g z,Nonempty (Peak v f b g z):=by
  have hT:Ticket v f b p m y:=by
    unfold Ticket dock;rw [Ash.March.match_eq (z:=code p) h.span.sun h.go]
    exact ⟨h,h.go.1.symm,h.go.2.le⟩
  obtain ⟨g,t,hg,hA⟩:=hT.top hn
  have he:(code g,t)∈closure (dome v f b):=subset_closure hg
  have hu:Continuous (fun z:Patch×ℝ=>score (form z.1)):=by unfold score Basin.form;dsimp;fun_prop
  obtain ⟨w,hw,hm⟩:=(compact h).exists_isMaxOn ⟨_,he⟩ hu.continuousOn
  let r:=form w.1
  have hr:Maximum v f b r:=by
    intro l x t hh
    obtain ⟨a,e,hi,he⟩:=hh.top hn
    exact he.trans (hm (show (code a,e)∈closure (dome v f b) from subset_closure hi))
  obtain ⟨z,hz,ht⟩:=mem_closure_iff_seq_limit.mp hw
  have hv:0<score r:=(mul_pos (neg_pos.mpr h.span.C) h.span.pos).trans_le (hr _ _ _ hT)
  refine ⟨r,w.2,⟨⟨fun n=>form (z n).1,fun n=>(z n).2,hz,ht.fst_nhds,ht.snd_nhds,hv,hr,?_⟩⟩⟩
  have hc:(v.C/v.B^2)≤r.C:=ge_of_tendsto ht.fst_nhds.fst_nhds.snd_nhds (Eventually.of_forall fun i=>(hz i).2.2.2.2)
  have hq:r.q=p.q:=by
    rw [←h.go.1]
    exact tendsto_nhds_unique ht.fst_nhds.fst_nhds.fst_nhds
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i=>(hz i).2.2.2.1.symm))
  have hs:0≤r.A:=ge_of_tendsto ht.fst_nhds.snd_nhds.fst_nhds (Eventually.of_forall fun i=>(hz i).1.span.pos.le)
  have hd:r.C<0:=neg_pos.mp (pos_of_mul_pos_left hv hs)
  refine ⟨hq.symm ▸ h.span.low,hq.symm ▸ h.span.high,hq.symm ▸ h.span.ne,hd.ne,h.span.theta.trans_le ?_⟩
  unfold Params.θ Params.k;rw [hq];exact add_le_add_left (h.go.2.symm.le.trans hc) _
end Chambers.Skies.Median.Haven.Hazel