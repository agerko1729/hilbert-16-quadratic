import SkiesAshFrame261
import AscendBasinReverse261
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
variable {M:Matrix2} {u m n:Plane} {c:ℝ} {g:Coeff} {w:Data}
def out (f:Coeff):=reflect (-f)
theorem out_join (h:JoinedIn U f g):JoinedIn U (out f) (out g):=
  reflected_path _ (flipped_path _ h)
structure Port (f:Coeff) (m:Plane) (g:Coeff) (n:Plane) where
  M:Matrix2
  u:Plane
  c:ℝ
  time:c<0
  neg:determinant M<0
  push:Pushes M u (c • f) g
  point:act M m+u=n
theorem route {r:Pole w} (h:r.Shore) (hs:r.σ=1):Nonempty (Port w.f w.q (model h.par) (h.val w.q)):=by
  have ht:h.T<0:=by simpa [hs] using h.clock
  have hv:h.ray.change.scale<0:=inv_neg''.mpr ht
  have hh:determinant (matrix h.ray)<0:=by
    change h.ray.change.scale*h.ray.s⁻¹-0*0<0
    simpa using mul_neg_of_neg_of_pos hv (inv_pos.mpr h.ray.hs)
  have hj:=(TraceWall.frame_scale (r.frame h.h) h.ray.change.scale).comp (push_model h.ray)
  refine ⟨⟨_,_,_,hv,?_,hj,?_⟩⟩
  · rw [det_comp];exact mul_neg_of_neg_of_pos hh (r.direct h.h)
  let W:(Tests.chart r.raw).Roots:=h.ray
  change act (compose (matrix W) r.M) w.q+(act (matrix W) r.off+0)=act (matrix W) (r.map w.q)+0
  simp [Pole.map,act_add,act_comp,add_assoc]
theorem passage (h:v.Placed p w):Nonempty (Port w.f w.q (model p) (vertex p)):=by
  have hu:=route h.coast rfl
  rwa [(h.coast.position h.weak).2,h.coincide] at hu
namespace Port
variable (h:Port f m g n)
def send (z:Coeff×Plane):=(change h.M h.u (h.c • z.1),act h.M z.2+h.u)
theorem ct:Continuous h.send:=
  (change_cont continuous_const continuous_const (by fun_prop) (fun _=>h.neg.ne)).prodMk (by unfold act;fun_prop)
def sends (z:Coeff×Plane):Port z.1 z.2 (h.send z).1 (h.send z).2:=
  ⟨h.M,h.u,h.c,h.time,h.neg,change_spec _ _ _ h.neg.ne,rfl⟩
theorem finish:h.send (f,m)=(g,n):=Prod.ext ((change_spec _ _ _ h.neg.ne).unique h.push) h.point
include h
theorem path (hr:f∈U):JoinedIn U f (out g):=by
  have hi:Pushes h.M h.u ((-h.c) • f) (-g):=by
    simpa only [neg_smul,one_smul] using TraceWall.frame_scale h.push (-1)
  have hp:=hi.comp (mirror_push (-g))
  have hs:=joined_scale hr (neg_pos.mpr h.time)
  exact hs.trans (hp.joined (by rw [det_comp];exact mul_pos_of_neg_of_neg (by norm_num [mirror2,Affine.determinant,wedge]) h.neg) hs.target_mem)
theorem sizes_same:sizes f m=sizes g n:=by
  have he:=(sizes_scale h.time.ne f m).trans (h.push.sizes_eq m)
  rwa [h.point] at he
theorem zero (he:vel f m=0):vel g n=0:=by
  rw [←h.point];exact (frame_zeros h.push m).mpr ((TraceWall.origin_scale h.time.ne).mpr he)
theorem trace_eq:tr g n=h.c*tr f m:=by
  have hh:=(h.push.eigenvalues m).1
  rwa [h.point,smul_tr] at hh
end Port
end Chambers.Skies.Median.Haven.Ash