import SkiesAshPort261
import SkiesYewPressure261
import AscendDuneClear261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Ash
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

open Trine Chambers.Affine Chart Wheel
variable {m n:Plane} {g:Coeff} {w:Data}
theorem Port.clear (h:Port f m g n) (he:¬circuit f):¬circuit g:=by
  intro hc;apply he
  have hi:=Bautin.circuit_scale (inv_ne_zero h.time.ne) (h.push.inverse.orbital.carry_circuit hc)
  simpa [smul_smul,h.time.ne] using hi
theorem Port.circle (h:Port f m g n) {G:Set Plane} (hg:Binest.Circle f m G):∃K,Binest.Circle g n K:=by
  let k:=clockChange f h.c h.time.ne
  have hh:Binest.Circle (h.c • f) m (k.map '' G):=⟨k.periodic hg.orbit,FourCycles.Conjugacy.surrounds_map k.map hg.around,(TraceWall.origin_scale h.time.ne).mpr hg.zero⟩
  have hv:=hh.push h.push
  rw [h.point] at hv
  exact ⟨_,hv⟩
theorem sole (h:Bank p) (ho:side p false) (m:Plane)
    (he:vel (model p) m=0) (_hd:0<det (model p) m) (ht:tr (model p) m=0):m=vertex p:=by
  have he' :=(evalu ..).trans he
  have ht':=(Ascend.trace ..).trans ht
  have hv:=Yew.trace_id h.left m
  rw [ht',he',Prod.snd_zero,mul_zero,mul_zero,zero_add] at hv
  rcases mul_eq_zero.mp hv.symm with e|e
  · exact (h.bay ho).unique _ ((sub_eq_zero.mp e).symm ▸ h.pos) he'
  have he:= (h.upper_zero he').2.2
  rw [show m.2= -1 by linarith only [e]] at he
  exact (h.away.ne' (by simp [Params.β,he])).elim
theorem quiet (h:Bank p) (hv:Proper v p) (hc:¬circuit (model p))
    (hf:∀G,¬Binest.Circle (model p) (vertex p) G):Hopf.Clean (model p) (vertex p):=by
  have ho:=hv.2.1.opens
  refine ⟨(evalu ..).symm.trans h.zero,by rw [←field_det,model_field];exact h.positive,
    (Ascend.trace ..).symm.trans h.weak,h.simple ho,h.toRest.toSun.infinity,hc,?_,sole h ho⟩
  intro z T hz
  obtain ⟨w,hw⟩:=hv.install
  obtain ⟨k⟩:=passage hw
  have he:=hz.projects
  rw [model_field] at he
  obtain ⟨G,hG⟩:=hw.Wake_iff.mpr ⟨_,he⟩
  obtain ⟨K,hK⟩:=k.circle hG
  exact hf _ hK
theorem silent (h:Bank p) (hv:Proper v p) (he:Bautin.Sky.Mismatch p):Hopf.Clean (model p) (vertex p):=by
  apply quiet h hv
  · intro hh
    obtain ⟨u⟩:=Larch.offshore hv h hh
    exact Dune.Wing.impossible u h.range he
  intro G hg
  have hd:=hg.orbit
  rw [model_field] at hd
  exact Dune.Equal.top_miss h.range he hd (FourCycles.Confinement.upper_orbit hd hg.around h.zero h.pos)
theorem tie_clean (h:Bank p) (hv:Proper v p) (hq:p.q<1/3) (hg:grade p=0) (ht:p.θ=0):
    Hopf.Clean (model p) (vertex p):=silent h hv (mismatch h.toRest hq ht hg)
end Chambers.Skies.Median.Haven.Ash