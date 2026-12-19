import SkiesHavenFirst261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open FourCycles FourCycles.Saddle
variable {p:Params} {x l n:ℝ}
open Offset (Raw)
def raw₀ (p:Params):Raw:=⟨p.q,1,p.C,1-p.A,p.e,p.j,p.A/(1+2*p.q)⟩
theorem raw_value (p:Params):(raw₀ p).make=Bautin.model p:=rfl
variable {r:Raw} (v:(Tests.chart r).Roots) (m:Chambers.Plane)
theorem scaled_image:v.change.map m=(m.1/(r.B*v.s),m.2/v.s):=by
  change v.matrix.apply m+0=_
  rw [add_zero]
  ext <;>simp [Perko.Chart.Roots.matrix,Perko.Mat.apply,Tests.chart,div_eq_mul_inv,mul_comm]
theorem scaled_det:det (raw₀ v.params).make (v.change.map m)=det r.make m/(r.B*v.s)^2:=by
  rw [scaled_image]
  have he:r.d=r.B*(v.s-v.r):=v.sum
  have hb:r.B≠0:=v.B_ne
  have hs:=v.hs.ne'
  simp [det,Raw.make,raw₀,Perko.Chart.Roots.params,Tests.chart,he]
  field_simp
theorem scaled_field (hb:r.B<0) (hy:0<m.2):
    Ux (v.change.map m)=Ux m/r.B ∧ Vx (raw₀ v.params) (v.change.map m)=Vx r m/(-r.B):=by
  have hs:=v.hs.ne'
  unfold Ux Vx
  rw [scaled_det,scaled_image,Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_neg (mul_neg_of_neg_of_pos hb v.hs)]
  constructor <;>field_simp
theorem scaled_first (hb:r.B<0) (hy:0<m.2) (ht:tr r.make m=0) (hd:0<det r.make m):
    Hopf.first (Bautin.model v.params) (v.change.map m)= -Hopf.first r.make m:=by
  have hj:tr (raw₀ v.params).make (v.change.map m)=0:=by
    rw [raw_value,←field_trace,show field (Bautin.model v.params)=v.params.field from rfl,v.trace,←Tests.spec,field_trace,ht,zero_div]
  have hk:0<det (raw₀ v.params).make (v.change.map m):=by
    rw [scaled_det];exact div_pos hd (sq_pos_of_ne_zero (mul_ne_zero hb.ne v.hs.ne'))
  have hi:0<(v.change.map m).2:=by rw [v.ordinate];exact div_pos hy v.hs
  have hh:=clip_id hj hk hi.ne'
  have ha:=clip_id ht hd hy.ne'
  obtain ⟨hu,hv⟩:=scaled_field v m hb hy
  rw [hu,hv,raw_value] at hh
  have hg:=flip (q:=r.q) (C:=r.C) (u:=Ux m) (v:=Vx r m) hb.ne
  change _=clip r.q 1 (r.C/r.B^2) _ _ at hh
  rw [←hh,←ha] at hg
  have hn:0<Vx r m:=div_pos (Real.sqrt_pos.mpr hd) hy
  field_simp [hb.ne] at hg
  linarith only [hg]
end Chambers.Skies.Median.Haven