import AscendDuneSillTrack261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

open Braid (Facet)
open Arch.Knit (key put)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (read p,(0:ℝ))

theorem ride {T:ℝ} (h₀:Braid.Pin f (game r d (u,0)) (ctr r d (u,0)) (edge r d (u,0)))
    (h:∀t∈Icc 0 T,Ready r d (u,t)):
    ∀t∈Icc 0 T,Braid.Pin f (game r d (u,t)) (ctr r d (u,t)) (edge r d (u,t)):=by
  let g:=fun y=>game r d (u,y)
  let m:=fun y=>ctr r d (u,y)
  let x:=fun y=>edge r d (u,y)
  apply Duets.forever (Q:=fun t=>Braid.Pin f (g t) (m t) (x t)) h₀
  · intro t ht hJ
    filter_upwards [((h _ ht).code.prodMk (h _ ht).height).eventually hJ.near] with s hs hS
    simp only [Shelf.recover] at hs
    exact hs _ (h _ hS).facet
  intro t ht hJ
  have hG:=h t (Ioc_subset_Icc_self ht)
  have hh:∀ᶠs in 𝓝[<] t,Braid.Pin f (g s) (m s) (x s):=
    (show ∀ᶠs in 𝓝[<] t,s∈Ioo 0 t from Ioo_mem_nhdsLT ht.1).mono fun _ hs=>hJ _ (Ioo_subset_Ico_self hs)
  have hf:Touch 2 true f (codeP (g t)):=(touch_closed 2 true f).mem_of_tendsto
    (hG.code.tendsto.mono_left nhdsWithin_le_nhds) (hh.mono (fun _ hs=>hs.touch))
  have hS:=hG.avoid (hh.frequently.mono (fun _ he=>⟨_,_,he⟩))
  have hU:=hG.facet
  exact ⟨hU.toGood,hU.small,hS,hU.cold,hU.edge,hU.flat,hf⟩

def trim (p:Params) (u:Shelf.Site):Base:=(u.2.1,(p.C+(1+p.q)*p.t^2)*(1-u.2.1)-u.2.2.1,u.2.2.2)
@[simp] theorem trim_frame (p:Params) (u:Base):trim p (frame p u)=u:=by simp [trim,frame]
theorem trim_lim (h:Sun p):Tendsto (fun z:Row=>trim p z.1) (𝓝 (pt p x)) (𝓝 (read p)):=by
  have hc:Continuous (fun z:Row=>trim p z.1):=by unfold trim;fun_prop
  simpa only [pt,←frame_read h,trim_frame] using hc.tendsto (pt p x)
theorem startP (h:Facet p m x):
    ∀ᶠz in 𝓝 (pt p x),∀u m,z.1=frame p u→ Braid.Pin f (body p u) m z.2→
      Braid.Pin f (game r d (u,0)) (ctr r d (u,0)) (edge r d (u,0)):=by
  filter_upwards [Braid.root k h,continuousAt_fst.eventually r.same,continuousAt_fst.eventually (Braid.nearby k h)]
    with z hh hu hv u m he hj
  have h₀:k.value z.1=0:=hh m (by rw [he];exact hj.facet)
  have hl:lead p d (u,0)=Arch.Arc.Loom.route k.value z.1:=by
    rw [Arch.Arc.Loom.route,h₀,he];simp [lead]
  have hr:bend r d (u,0)=z.1:=by rw [bend,hl,hu]
  have ht:Facet (param z.1) (a.mark z.1) (k.turn z.1):=hv h₀
  have hC:¬circuit (model (param z.1)):=by rw [he];exact hj.safe
  have hT:Touch 2 true f (codeP (param z.1)):=by rw [he];exact hj.touch
  rw [game_eq,ctr,edge,hr]
  exact ⟨ht.toGood,ht.small,hC,ht.cold,ht.edge,ht.flat,hT⟩

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
