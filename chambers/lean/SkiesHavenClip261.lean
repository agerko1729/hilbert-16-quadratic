import TestModal261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine FourCycles.Focus.General
open Offset (Raw)
def clip (q B C u v:ℝ):=(B-(2*q+1)*u)*(q*v^2+(q-1)*u^2-B*u+C)+(2*q+1)*u*v^2
def Ux (m:Plane):=m.1/m.2
def Vx (b:Raw) (m:Plane):=Real.sqrt (det b.make m)/m.2
variable {b:Raw} {m:Plane}
theorem clip_id (ht:tr b.make m=0) (hd:0<det b.make m) (hy:m.2≠0):
    (Vx b m)^3*Hopf.first b.make m=clip b.q b.B b.C (Ux m) (Vx b m):=by
  have hv:Vx b m≠0:=div_ne_zero (Real.sqrt_pos.mpr hd).ne' hy
  rw [Hopf.first,Tests.modal ht hd hy,D4_formula]
  simp only [Tests.model,show m.1/m.2=Ux m from rfl,show Real.sqrt (det b.make m)/m.2=Vx b m from rfl]
  unfold clip;field_simp;ring
set_option maxHeartbeats 700000 in
theorem twist {k z l t u v:ℝ} (hl:l≠0) (_ht:t≠0) (hh:l=t*((u+z)^2+v^2)):
    l*clip (z/l) (2*k*(z/l)-k-1) (k*(k*(z/l)-1)) (k-t*(u+z)) (t*v)=
    t^2*clip k (l-(2*k-1)*z) (-z*(l-k*z)) u v:=by
  unfold clip
  field_simp
  rw [hh];ring
theorem flip {q B C u v:ℝ} (h:B≠0):
    B^3*clip q 1 (C/B^2) (u/B) (v/(-B))=clip q B C u v:=by
  unfold clip;field_simp
end Chambers.Skies.Median.Haven