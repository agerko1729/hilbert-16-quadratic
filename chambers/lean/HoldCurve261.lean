import HoldShelf261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (u w L X D Box)
open Glide (K)
variable (P:Base) (r:ℝ) (B:Plane)
def rho:=(1+r^2-3*(B.1*r+B.2))/(L P r+w P r)
def slopeW:=B.1-r+(2*r-P.d)*rho P r B
def slopeD:=6*P.h*B.2+4*(2*P.b-P.a)*B.1
def slopeX:=(-2*(P.a+P.d*B.1)*(X P)^2-3*K P*B.2+P.h*X P+P.d*B.1)/P.d
def ramp (x v t:ℝ):=x+v*t
theorem ramp_rate (x v:ℝ) : HasDerivAt (ramp x v) v 0:=by
  unfold ramp
  simpa only [mul_one,id_eq] using ((hasDerivAt_id (0:ℝ)).const_mul v).const_add x
@[simp] theorem ramp0 (x v:ℝ):ramp x v 0=x:=by simp [ramp]
def curve (t:ℝ):Base:=
  let x:=ramp P.a (-2*B.1) t
  let y:=ramp P.b B.1 t
  let z:=ramp P.d 1 t
  let k:=ramp r (rho P r B) t
  (((x,y),(z-k*((1-x)+(y+k^2-z*k)),z)),P.z)
def ride (t:ℝ):SetPoint:=(curve P r B t,ramp r (rho P r B) t)
theorem root_ride (t:ℝ):(ride P r B t).1.cubic (ride P r B t).2=0:=by
  unfold ride curve Base.cubic Base.a Base.b Base.h Base.d;dsimp only;ring
theorem fixed (t:ℝ):K (curve P r B t)=K P:=by
  unfold K curve Base.a Base.b ramp;dsimp only;ring
theorem time_ride (t:ℝ):(curve P r B t).d=P.d+t:=by simp [curve,Base.d,ramp]
variable {P r}
theorem curve0 (hr:P.cubic r=0):curve P r B 0=P:=by
  have he:P.d-r*((1-P.a)+(P.b+r^2-P.d*r))=P.h:=(scale_mark hr).symm
  simp only [curve,ramp0,he];rfl
theorem ride0 (hr:P.cubic r=0):ride P r B 0=(P,r):=by simp only [ride,curve0 B hr,ramp0]
theorem rising (h:0<L P r+w P r):HasDerivAt (fun t=>(curve P r B t).h) (3*B.2) 0:=by
  have hx:=ramp_rate P.a (-2*B.1)
  have hy:=ramp_rate P.b B.1
  have hz:=ramp_rate P.d 1
  have hk:=ramp_rate r (rho P r B)
  have hv:=hz.sub (hk.mul ((hx.const_sub 1).add ((hy.add (hk.pow 2)).sub (hz.mul hk))))
  apply hv.congr_deriv
  have he:rho P r B*(L P r+w P r)=1+r^2-3*(B.1*r+B.2):=div_mul_cancel₀ _ h.ne'
  unfold L w at he
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,ramp0,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  linear_combination -he
theorem departure (h:0<L P r+w P r) : HasDerivAt (curve P r B) (E B) 0:=
  (((ramp_rate P.a (-2*B.1)).prodMk (ramp_rate P.b B.1)).prodMk
    ((rising B h).prodMk (ramp_rate P.d 1))).prodMk (hasDerivAt_const _ _)
theorem Edge.forward {f:Coeff} {l:ℝ} (h:Edge f (P,r)) (hp:Box P r) (hb:Pass P B l):
    ∀ᶠ t in 𝓝[>] (0:ℝ),ride P r B t∈riders f:=by
  have hd:=departure B (add_pos hp.axis hp.width)
  have hx:=hd.tendsto_slope_zero_right
  simp only [zero_add,curve0 B hp.root] at hx
  have he:Tendsto (ride P r B) (𝓝[>] (0:ℝ)) (𝓝 (P,r)):=by
    have hs:ContinuousAt (ride P r B) 0:=hd.continuousAt.prodMk (ramp_rate r _).continuousAt
    simpa only [ride0 B hp.root] using hs.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [(hx.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)).eventually
    (cone_reach hp hb h.lower),self_mem_nhdsWithin,he.eventually hp.near] with t ht hy hz
  have hu:0<t:=hy
  have hm:curve P r B t∈interior (space f):=by
    simpa only [id_eq,smul_smul,mul_inv_cancel₀ hu.ne',one_smul,add_sub_cancel] using ht hu
  have hh : curve P r B t∈space f:=interior_subset hm
  exact ⟨hh,hz (root_ride ..)⟩
end Chambers.Sct.Hold