import DeltaCape261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
open FourCycles (Params)
open ChamberPressure (Branch)
variable {p:Params} {σ:ℝ}
def scale (p:Params) (σ:ℝ):Space:=((-p.q,σ),1/p.A)
theorem ts (p:Params) (σ:ℝ):t (scale p σ)=p.t:=by simp [t,scale,Params.t,H]
theorem role (h:Dock p) (hc:p.C*σ^2=1):
    1+N (scale p σ)-e (scale p σ)*R (scale p σ)= -(σ^2/p.A*p.e):=by
  have ha:=h.apos
  have hk:=h.toWall.kpos
  have hd:=ChamberWeakPath.pos h.toWall
  have hq:=h.dn
  have hs:σ≠0:=by rintro rfl;norm_num at hc
  have hv:p.C=1/σ^2:=(eq_div_iff (pow_ne_zero _ hs)).mpr hc
  rw [(ChamberWeakPath.values h.toWall).1,ChamberWeakPath.ew,Params.γ,hv,N,R,ts]
  dsimp only [scale,H,e,r]
  have hh: -p.q+(1+ -p.q)*(1/p.A)=(p.k-p.q*p.A)/p.A:=by unfold Params.k;field_simp;ring
  rw [hh]
  field_simp [h.nz]
  unfold Params.k
  ring
theorem source (h:Dock p) (hc:p.C*σ^2=1) (x y:ℝ):
    P (scale p σ) y x=p.q*x^2+σ*(1/p.A-1+y)*x+(σ/p.A)^2*(p.C*(p.A*y)^2+p.e*(p.A*y)+p.j):=by
  let v:=scale p σ
  have ht:y-N v+e v*R v=y+1+σ^2/p.A*p.e:=by linarith only [role h hc]
  rw [P,ht,g,ts,(ChamberWeakPath.values h.toWall).2,ChamberWeakPath.jh]
  have ha:=h.apos
  dsimp only [scale,H,e,r]
  field_simp
  linear_combination -(p.A^2*(y^2-1))*hc
theorem null (h:Dock p) (hc:p.C*σ^2=1) (hy:0<y):
    P (scale p σ) y (turn (scale p σ) y)=(σ/p.A)^2*p.R (p.A*y):=by
  rw [source h hc,turn,g,ts,p.R_expand (mul_pos h.apos hy).ne']
  dsimp only [r,e,scale]
  have ha:=h.apos
  field_simp;ring
def coord (p:Params) (σ y z:ℝ):=σ/p.A*((z-p.A*p.t)/(p.A*y))
theorem base_coord (h:Dock p) (hy:0<y):coord p σ y 0=turn (scale p σ) y:=by
  rw [coord,turn,g,ts]
  dsimp only [r,e,scale]
  have ha:=h.apos
  field_simp;ring
theorem speed (h:Dock p) (hy:0<y) (z:ℝ):Q (scale p σ) y (coord p σ y z)=σ*z/p.A^2:=by
  rw [Q,coord,g,ts]
  dsimp only [r,e,scale]
  have ha:=h.apos
  field_simp;ring
end Chambers.Jetty.Triangle