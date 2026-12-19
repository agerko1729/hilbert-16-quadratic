import SkiesJetPoles261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Sct Sct.Cut
def flow (x:Plane):Plane:=(x.2+1-x.1,1/x.1-1)
def site (x:Plane):Plane:=(1/(1+x.2),x.1-1+1/(1+x.2))
def liftD (x u:Plane):Plane:=(u.2-u.1,-u.1/x.1^2)
def siteD (x u:Plane):Plane:=(-u.2/(1+x.2)^2,u.1-u.2/(1+x.2)^2)
theorem flow_site (x:Plane):flow (site x)=x:=by ext <;>simp [flow,site];ring
theorem site_flow (x:Plane):site (flow x)=x:=by ext <;>simp [flow,site];ring
theorem wedge_d (x u v:Plane) : wedge (liftD x u) (liftD x v)=wedge u v/x.1^2:=by
  unfold wedge liftD;ring
theorem cancelD {x:Plane} (h:0<x.1) (v:Plane) : siteD (flow x) (liftD x v)=v:=by
  ext <;>simp [siteD,flow,liftD] <;>field_simp;ring
theorem site_diff {f:ℝ→Plane} {v:Plane} (h:HasDerivAt f v 0) (hx:0<1+(f 0).2):
    HasDerivAt (fun t=>site (f t)) (siteD (f 0) v) 0:=by
  have hy:HasDerivAt (fun t=>(f t).2) v.2 0:=h.snd
  have hk:HasDerivAt (fun t=>(f t).1) v.1 0:=h.fst
  have he:=(hasDerivAt_const 0 1).div (hy.const_add 1) hx.ne'
  refine (he.prodMk ((hk.sub_const 1).add he)).congr_deriv ?_
  unfold siteD;ext <;> dsimp <;> ring
namespace Table
variable (P:Table) {x:Plane}
def rawC (x:Plane):Plane:=(P.k*P.deltaV*x.2+P.r*P.hdot*x.1*x.2-P.k*P.pdot 0*x.2^2,0)
def rawD (x v:Plane):Plane:=
 ((1+2*P.k*x.1-P.r*P.h*x.2)*v.1-(P.k*P.V+1+P.r*P.h*x.1+2*P.k*P.A*P.B*P.v*x.2)*v.2,
 (1+x.2)*v.1+(x.1-1)*v.2)
def rawT (x:Plane):=P.r*(x.1-P.h*x.2)
theorem trace_eq (x:Plane) (hx:0<x.1):P.rawT (flow x)=P.divg x+2*x.2:=by
  unfold rawT divg flow damp;rw [P.re];dsimp;field_simp;ring
theorem dynamics (h:P.Aligned) (hx:0<x.1):P.rawF (flow x)=liftD x (P.dyn x):=by
  have hd:P.damp x.1=(x.1-1)*(P.r*P.h-P.r*x.1)/x.1:=by unfold damp;ring
  unfold rawF raw flow liftD dyn;rw [hd,P.he h,P.re]
  unfold fire pi G V a b c
  ext <;> dsimp <;> field_simp <;> ring
theorem vary (h:P.Aligned) (hx:0<x.1):P.rawC (flow x)=liftD x (P.change x):=by
  have hd:P.r*P.hdot= -P.k*P.deltaT:=by unfold k r;linarith only [P.aligned h]
  have he:P.dampDot x.1= -P.k*P.deltaT*(x.1-1)/x.1:=by unfold dampDot;rw [←hd];ring
  unfold rawC flow liftD change;rw [he,hd]
  unfold fireDot pdot gdot
  ext <;> dsimp <;> field_simp <;> ring
def place (x:Plane):=site (act P.map x)
theorem first_mark:P.place 0=(1,0):=by rw [place,act_zero];simp [site]
theorem peg:P.place (1,0)=(P.B,0):=by
  unfold place site act map axis;dsimp
  have he:=P.ze';unfold b;ext <;> simp only [mul_one,mul_zero,add_zero,←sub_eq_add_neg] <;>
    rw [he] <;> field_simp [P.big.ne'] <;> ring
theorem inverse_site (x:Plane):act (inv P.map) (flow (P.place x))=x:=by
  rw [place,flow_site,inv_act _ _ P.mp.ne']
theorem inject_place:Function.Injective P.place:=by
  intro x y he;rw [←P.inverse_site x,he,P.inverse_site]
theorem location (hc:Cut.cone P.sec x) (he:x≠(1,0)): (P.place x).1∈Ioo 0 P.B:=by
  have hi:=hc.strict he P.base_side.1 P.base_side.2
  have hj:1/P.B<1+(act P.map x).2:=by
    rw [←P.ze'];unfold act map axis;dsimp;linarith only [mul_lt_mul_of_pos_left hi P.zp]
  exact ⟨one_div_pos.mpr ((one_div_pos.mpr P.big).trans hj),
    by simpa only [one_div_one_div,place,site] using one_div_lt_one_div_of_lt (one_div_pos.mpr P.big) hj⟩
theorem land (hc:Cut.cone P.sec x) : (P.place x).1∈Ioc 0 P.B:=by
  rcases eq_or_ne x (1,0) with rfl|he
  · rw [P.peg];exact ⟨P.big,le_rfl⟩
  exact ⟨(P.location hc he).1,(P.location hc he).2.le⟩
theorem parts (h:P.Aligned):Hold.parted P.sec:=by
  intro x hc he
  rcases eq_or_ne x (1,0) with he'|hn
  · exact .inr he'
  left
  have hz:=P.location hc hn
  let z:=P.place x
  have hh:=P.dynamics h hz.1
  rw [place,flow_site,P.eqn h,he,act_zero,smul_zero] at hh
  have ha: P.dyn z=0:=by
    rw [←cancelD hz.1 (P.dyn z)]
    change 0=liftD z (P.dyn z) at hh
    rw [←hh];simp [siteD]
  have hu:z.2=0:=by
    have hu: -z.1*z.2=0:=congrArg Prod.fst ha
    exact (mul_eq_zero.mp hu).resolve_left (neg_ne_zero.mpr hz.1.ne')
  have hv:P.fire z.1=0:=by simpa [dyn,hu] using congrArg Prod.snd ha
  have he:z=(1,0):=by
    by_contra hn'
    have hg:=P.den_pos ⟨hz.1,hz.2.le⟩ hn'
    rw [P.tap] at hv
    rw [den,hu,(mul_eq_zero.mp hv).resolve_left (sub_ne_zero.mpr hz.2.ne)] at hg
    norm_num at hg
  exact P.inject_place (he.trans P.first_mark.symm)
end Table
end Chambers.Skies.Median.Jet