import LagChart261
import AscendValeOuter261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Lag
open FourCycles (Params launch markRay rayReturn)
open FourCycles.Confinement (HasRay)
open Chambers.Affine Wheel
variable {f g:Coeff} {m:Plane} {S K:Set Plane} {D J:ℝ}
open Ascend.Basin Ascend.Basin.Turn
variable {p:Params}

theorem updraft (he:p.field.eval m=0) (hy:0<m.2):Rise p.field m:=by
  intro x hx
  have hh:=congrArg Prod.snd he
  simp [launch,Params.field,FourCycles.Field.eval,FourCycles.Poly.eval] at hh ⊢
  nlinarith only [hh,mul_pos hx hy]

theorem barrier {L:Deform} (hr:p.saddleRange) (hm:m∈p.field.good) (hy:0<m.2)
    (ht:p.field.trace m<0) (hj:Vale.Core p m J) (hg:Guard g K)
    (he:Breaks L (central p m) g K) (hp:L.pushes (central p m) K)
    (hi:∀ t∈Icc 0 J,L.R (launch 0 t)∈Wheel.inner K):Vale.Above p m J:=by
  have hu:=updraft hm.1 hy
  have hc:Rise (field (central p m)) 0:=by
    intro x hx;rw [←launch_shift m x,centered hm.1];exact hu _ hx
  have hw:=area_eigen hm.1
  have hd:0<det (central p m) 0:=by
    rw [←field_det,hw.2];nlinarith only [hm.2,sq_nonneg (p.field.trace m)]
  have ht':tr (central p m) 0<0:=by rw [←field_trace,hw.1];exact ht
  have ha:=shift hm.1 (trap hg (rotor hm hy) he hp (marks hr hm.1) hd ht' hc hj.1.le hi)
  obtain ⟨R,hR,hs,hv⟩:=above hm.1 hu (hj.2.1 J ⟨hj.1,le_rfl⟩) (sub_neg.mp hj.2.2) ha
  exact ⟨R,hR,hs,sub_pos.mpr hv⟩
end Chambers.Lag