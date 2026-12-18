import StrandApex261

/-! Choose powers simultaneously for all q in a
    small neighborhood. One controls the linear
    forcing, the other dominates the upper area. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
namespace Edge
variable {d u r l N B T Y q C A:ℝ}
structure Slope (d u r l:ℝ):Prop where
  pos:0<d
  next:d<u
  above:u<r
  short:r<1/3
  high:0<l
  power:2*(1+l)*r<1
  large:2<(1+l)*(1+2*d-r)

theorem choose (hq:0<q) (hu:q<1/3):∃ d u r l,Slope d u r l ∧ q∈Ioo d u:=by
  have hh:2/(1+q)<1/(2*q):=by rw [div_lt_div_iff₀ (by positivity) (by positivity)];linarith only [hu]
  obtain ⟨z,h₁,h₂⟩:=exists_between hh
  have hz:1<z:=(show 1<2/(1+q) by rw [lt_div_iff₀ (by positivity)];linarith only [hu]).trans h₁
  have hr:2*z*q<1:=by linarith only [(lt_div_iff₀ (by positivity:0<2*q)).mp h₂]
  have he:2<z*(1+2*q-q):=by linarith only [(div_lt_iff₀ (by positivity:0<1+q)).mp h₁]
  have hc:ContinuousAt (fun t:ℝ=>2*z*t) q:=by fun_prop
  have hd:ContinuousAt (fun t:ℝ=>z*(1+2*q-t)) q:=by fun_prop
  obtain ⟨r,hr,hk,hh⟩:=((show ∀ᶠ t in 𝓝[>] q,t∈Ioo q (1/3) from Ioo_mem_nhdsGT hu).and
    (((hc.eventually_lt_const hr).and (hd.eventually_const_lt he)).filter_mono nhdsWithin_le_nhds)).exists
  have hc:ContinuousAt (fun t:ℝ=>z*(1+2*t-r)) q:=by fun_prop
  obtain ⟨d,hd,hg⟩:=((show ∀ᶠ t in 𝓝[<] q,t∈Ioo 0 q from Ioo_mem_nhdsLT hq).and
    ((hc.eventually_const_lt hh).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨u,hu,hu'⟩:=exists_between hr.1
  refine ⟨d,u,r,z-1,⟨hd.1,hd.2.trans hu,hu',hr.2,sub_pos.mpr hz,?_,?_⟩,hd.2,hu⟩
  · linarith only [hk]
  linarith only [hg]

def K (r T y:ℝ):=T^(1-r)*y^r/2
theorem Kpos (hT:0<T) (hy:0<Y):0<K r T Y:=by unfold K;positivity
theorem roof (hT:0<T):K r T T=T/2:=by rw [K,←Real.rpow_add hT,sub_add_cancel,Real.rpow_one]
theorem mono {y:ℝ} (hT:0<T) (hr:0<r) (hY:0<Y) (hy:Y≤y):K r T Y≤K r T y:=by
  unfold K
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hY.le hy hr.le) (by positivity)) (by norm_num)
theorem split (hT:0<T):K r T (T^(-l))=T^(1-(1+l)*r)/2:=by
  rw [K,←Real.rpow_mul hT.le,←Real.rpow_add hT,show 1-r+-l*r=1-(1+l)*r by ring]
theorem growth1 (hT:0<T):4*(K r T (T^(-l)))^2=T*T^(1-2*(1+l)*r):=by
  rw [split hT,div_pow,←Real.rpow_mul_natCast hT.le]
  norm_num
  rw [show (1-(1+l)*r)*2=1+(1-2*(1+l)*r) by ring,Real.rpow_add hT,Real.rpow_one]
  ring
theorem growth2 (hT:0<T):K r T (T^(-l))*(2*T^(-l))^(-2*d)/(T^(-l))=
    (2:ℝ)^(-2*d)/2*T*T^(1-2*d)*T^((1+l)*(1+2*d-r)-2):=by
  rw [split hT,Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hT.le]
  have he:T^(1-(1+l)*r)*T^(-l*(-2*d))/(T^(-l))=T*T^(1-2*d)*T^((1+l)*(1+2*d-r)-2):=by
    rw [←Real.rpow_add hT,←Real.rpow_sub hT,show 1-(1+l)*r+-l*(-2*d)- -l=
      (1+(1-2*d))+((1+l)*(1+2*d-r)-2) by ring,Real.rpow_add hT,Real.rpow_add hT,Real.rpow_one]
  linear_combination ((2:ℝ)^(-2*d)/2)*he
end Edge
end Chambers.Sct.Jump.Fade
