import SkiesHavenBare261
import AscendRootsMap261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open Chambers.Affine Trine Chart Wheel
variable {m u:Plane} {M:Matrix2} {s c:ℝ} {g:Coeff}
def Draw (s:ℝ) (f:Coeff) (m:Plane):=∀ᶠ g:Coeff in 𝓝 f,vel g m=0→0<s*tr g m→∃G,(field g).PeriodicOrbit G
theorem draw (h:Vale.Core p (vertex p) y) (hz:vel (model p) (vertex p)=0)
    (ht:tr (model p) (vertex p)=0) (hd:0<det (model p) (vertex p)):Draw 1 (model p) (vertex p):=by
  have hv:Bare (model p) (vertex p) y:=by unfold Bare;rw [model_field];exact h
  have hc:Continuous (fun g:Coeff=>(g,vertex p)):=by fun_prop
  filter_upwards [(hc.tendsto (model p)).eventually (hv.forces hz ht hd)] with g hg he hu
  exact hg he (by simpa only [one_mul] using hu)
theorem Draw.frame (h:Pushes M u f g) (ha:Draw s g (act M m+u)):Draw s f m:=by
  let F:=change M u
  have hc:Continuous F:=change_cont continuous_const continuous_const continuous_id (fun _=>h.nonsingular)
  have hk (r:Coeff):Pushes M u r (F r):=change_spec _ _ _ h.nonsingular
  have ht:=hc.tendsto f
  rw [(hk f).unique h] at ht
  filter_upwards [ht.eventually ha] with r hr he hs
  obtain ⟨G,hG⟩:=hr ((frame_zeros (hk r) m).mpr he) (by rwa [((hk r).eigenvalues m).1])
  exact ⟨_,(hk r).inverse.conjugacy.periodic hG⟩
theorem Draw.backward (h:Draw 1 (c • f) m) (hc:c<0):Draw (-1) f m:=by
  have ht:= (show Continuous (fun g:Coeff=>c • g) by fun_prop).tendsto f
  filter_upwards [ht.eventually h] with g hg he hs
  have hv:0<1*tr (c • g) m:=by rw [one_mul,smul_tr];exact mul_pos_of_neg_of_neg hc (by simpa using hs)
  obtain ⟨G,hG⟩:=hg ((TraceWall.origin_scale hc.ne).mpr he) hv
  exact ⟨_,(clockChange _ _ hc.ne).symm.periodic hG⟩
variable {w:Trine.Data}
theorem Deck.Installed.draw (h:v.Installed p w) (hy:Vale.Core p (vertex p) y):Draw (-1) w.f w.q:=by
  let W:=v.normalize p h.go h.quay.A
  have he:W.params=p:=v.exact_model p h.go h.quay.A
  have hm:act (matrix W) (v.map p w.q)+0=vertex p:=by
    rw [mat,h.edge,Deck.edge,v.direct_map h.high.ne',v.scaled h.go h.quay.A,apex p h.quay.A]
  have hf:=v.posture p h.high.ne'
  change Pushes _ _ (v.rf p) _ at hf
  rw [←h.eq] at hf
  have hs:W.change.scale<0:=inv_neg''.mpr v.clock
  have hp:=push_model W
  rw [congrArg model he] at hp
  have hz:vel (model p) (vertex p)=0:=by
    rw [←hm,hp.forward,vel,smul_hom]
    have hh:vel (v.raw p).make (v.map p w.q)=0:=(frame_zeros hf _).mpr h.h.zn.2.1
    rw [show hom _ _ 1=0 from hh,smul_zero,act_zero]
  have ht:tr (model p) (vertex p)=0:=by rw [←hm,(hp.eigenvalues _).1,smul_tr,Deck.map,(hf.eigenvalues _).1,h.weak,mul_zero]
  have hd:0<det (model p) (vertex p):=by
    rw [←hm,(hp.eigenvalues _).2,smul_det,Deck.map,(hf.eigenvalues _).2]
    exact mul_pos (sq_pos_of_ne_zero hs.ne) (by have ha:=h.coast.ht;unfold Turns at ha;linarith only [ha,sq_nonneg (tr w.f w.q)])
  have hu:=Haven.draw hy hz ht hd
  rw [←hm] at hu
  exact ((hu.frame hp).backward hs).frame hf
end Chambers.Skies.Median.Haven