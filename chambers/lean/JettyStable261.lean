import JettyInitial261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Wheel Lag Lift
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J d:ℝ} {z:ℝ→Space}
open Ascend.Basin (Area Patch code form)
open Ascend.Basin.Turn (central)
variable {p:Params} {r:ℝ}
open Ascend.Basin (Index δ)
open Ascend.Basin.Vale (Core Above Pin)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {a:Patch→Plane}
open Ascend (Base)
open Crest.Transfer (Input step first advance)
variable {z:Patch} {e:Base}
open Ascend.Basin (Curl)
theorem band {L:ℝ} (hi:Index p) (h:Pin p m a) (he:p.field.eval m=0)
    (hv:∀ s∈Icc L J,HasRay p.field m s):
    ∀ᶠ z in 𝓝 (code p),∀ s∈Icc L J,HasRay (form z).field (a z) s:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s hs
  have hu:ContinuousAt (fun t:Patch×ℝ=>(t.2,t.1)) (code p,s):=by fun_prop
  exact hu.eventually (Ascend.Basin.Vale.echoes hi h he (hv s hs)).2
theorem continuity (h:Pin p m a):ContinuousAt (fun v:Patch=>(form v).field.trace (a v)) (code p):=by
  have ha:=h.smooth.continuousAt
  simp only [FourCycles.Field.trace,Params.field,FourCycles.Poly.dx,FourCycles.Poly.dy,form]
  fun_prop (disch:=assumption)
theorem grows {L I:ℝ} (w:Curl p m L I J) (hi:Index p) (h:Pin p m a):
    ∀ᶠ z in 𝓝 (code p),Curl (form z) (a z) L I J:=by
  have hs (t:ℝ) (ht:t∈Icc L J):Tendsto (fun v=>δ (form v) (a v) t) (𝓝 (code p)) (𝓝 (δ p m t)):=by
    simpa [h.point] using (Ascend.Basin.Vale.echo_cont hi h w.zero (w.ret t ht)).tendsto
  have hu:0<(a (code p)).2:=by rw [h.point];exact w.pos
  have ht:(form (code p)).field.trace (a (code p))<0:=by simpa [h.point] using w.sink
  have hv: L≤J:=(w.li.trans w.ij).le
  filter_upwards [h.trueAt,h.smooth.continuousAt.snd.eventually_const_lt hu,(continuity h).eventually_lt_const ht,
    band hi h w.zero w.ret,(hs _ ⟨le_rfl,hv⟩).eventually (Iio_mem_nhds w.left),
    (hs _ ⟨w.li.le,w.ij.le⟩).eventually (Ioi_mem_nhds w.up),(hs _ ⟨hv,le_rfl⟩).eventually (Iio_mem_nhds w.down)]
    with z he hp ht hr hl hu hd
  exact ⟨he,hp,ht,w.li,w.ij,hr,hl,hu,hd⟩
theorem pending {L I:ℝ} (w:Curl p m L I J) (hi:Area p) (hn:p.q<0) (h:Pin p m a):
    ∀ᶠ z in 𝓝 (code p),ClosedSide a z J → Nonempty (Pair (form z) (a z)):=by
  filter_upwards [grows w hi.toIndex h,Trident.vicinity hi hn,repin h] with z hu ht ha hs
  exact pair (hu.prepared ht.1 ha hs) hu.sink
end Chambers.Jetty