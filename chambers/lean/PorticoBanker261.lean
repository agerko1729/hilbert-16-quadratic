import PorticoMoss261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Banker
open FourCycles (Params)
open Bautin (model)
open Ascend (omega vertex ratio₀)
open Ascend.Basin (Mark)
open Ascend.Focused (strength)
variable {p:Params} {u:Data}
def U (p:Params):=1+2*p.q
def W (p:Params):=(omega p)^2
lemma det_eq (h:Mark p):det (model p) (vertex p)=W p:=by
  unfold W omega FourCycles.Confinement.freq
  rw [Real.sq_sqrt h.positive.le,←field_det,Ascend.model_field]
lemma jac_eq (h:Mark p):jac (model p) (vertex p)=((p.t,p.A),(-p.t+2*p.C*p.A+p.e,-p.t)):=by
  have hi:=Ascend.id_t h.range
  ext <;>simp [jac,model,vertex] <;>linarith only [hi]
lemma rate_eq:Compass.rate (model p) v=U p*v.1+v.2:=by simp [Compass.rate,model,tr,U];ring
lemma curve (h:Mark p) (hv:Hopf.first (model p) (vertex p)=0):
    (p.k-p.q*p.A)*W p=(1+p.A)*(-p.k*p.t^2+p.t*p.A+p.C*p.A^2):=by
  have hi:=h.value
  rw [hv,mul_zero] at hi
  have hh:ratio₀ p*W p= -p.k*p.t^2+p.t*p.A+p.C*p.A^2:=div_mul_cancel₀ _ (pow_ne_zero _ h.freq_pos.ne')
  unfold Params.k at hh ⊢
  linear_combination W p*hi+(1+p.A)*hh
lemma tall (h:Mark p):weight (model p) (vertex p) (1,0)=W p*(U p)^2+(1+p.A)^2:=by
  have hh:U p*p.t=1:=Ascend.id_t h.range
  simp [weight,det_eq h,jac_eq h,rate_eq,act,hh]
lemma count (h:Mark p) (hv:Hopf.first (model p) (vertex p)=0):
    strength p*numerator (model p) (vertex p) (1,0)=weight (model p) (vertex p) (1,0):=by
  have hi:=curve h hv
  have hk:U p*p.t=1:=Ascend.id_t h.range
  rw [tall h]
  have hj:numerator (model p) (vertex p) (1,0)=
      U p*(W p*p.q+p.q*p.t^2+p.t*p.A+p.C*p.A^2)+p.t*p.A:=by
    rw [numerator,det_eq h,jac_eq h,rate_eq];simp [act,hom,model];left;ring
  rw [hj,show strength p=U p*(1+p.A) from rfl]
  unfold Params.k at hi
  linear_combination -(U p)^2*hi+(1+p.A)*(U p*p.t+1+p.A)*hk
lemma product (h:Mark p):p.k*(U p)^2*p.θ=p.k*(U p)^2*p.C+p.q*(1+p.q):=by
  unfold Params.θ
  have hb:=h.bank
  have hk:=h.k_pos
  unfold U;field_simp
lemma forge (h:Mark p) (hv:Hopf.first (model p) (vertex p)=0):
    (p.k-p.q*p.A)*flame (model p) (vertex p) (1,-U p)=(1+p.A)^2*(p.k*(U p)^2*p.θ):=by
  have hi:=curve h hv
  have hk:U p*p.t=1:=Ascend.id_t h.range
  let M:=p.q-U p+p.C*(U p)^2
  have he:flame (model p) (vertex p) (1,-U p)=(1+p.A)*M+1+(U p)^2*(p.t-2*p.C*p.A-p.e):=by
    unfold flame;rw [jac_eq h,rate_eq]
    simp [act,model,hom,M];linear_combination (1+p.q-U p+p.C*(U p)^2)*hk
  have hh:p.A*flame (model p) (vertex p) (1,-U p)=p.A*((1+p.A)*M+1)+(U p)^2*W p+1:=by
    rw [he,W,h.sq];linear_combination (U p*p.t+1)*hk
  apply mul_left_cancel₀ h.pos.ne'
  rw [mul_left_comm,hh,product h]
  unfold M U Params.k at *
  linear_combination (1+2*p.q)^2*hi+
    (1+p.A)*(-(1-p.q)*((1+2*p.q)*p.t+1)+(1+2*p.q)*p.A)*hk
lemma melt (h:Mark p) (hv:Hopf.first (model p) (vertex p)=0)
    (hw:Frame u (model p) (vertex p)):strength p*(-Data.heat u)=1:=by
  have hp:0<weight (model p) (vertex p) (1,0):=by rw [tall h];unfold W;have:=h.pos;positivity
  apply mul_right_cancel₀ hp.ne';rw [mul_assoc,←hw.measure,one_mul,count h hv]
lemma tower (h:Mark p) (hv:Hopf.first (model p) (vertex p)=0) (hq:p.q<0)
    (hl:leadingTag (model p)= -2) (hw:Frame u (model p) (vertex p)):Data.Tower u:=by
  obtain ⟨s,hs,hv'⟩:=hw.heat (show (1,0)≠(0:Plane) by simp)
  rw [Hinge.Pier.measured h,hv,mul_zero] at hv'
  have ht:=melt h hv hw
  have h₀:0<strength p:=by linarith only [h.strength]
  have hb:0< -Data.heat u:=pos_of_mul_pos_right (ht.symm ▸ zero_lt_one) h₀.le
  have hk:0<flame (model p) (vertex p) (1,-U p):=by
    have h₁:=h.k_pos;have h₂:=h.pos;have h₃:=h.theta;have h₄:0<U p:=h.bank
    apply pos_of_mul_pos_right _ (show 0≤p.k-p.q*p.A by linarith only [h₁,mul_neg_of_neg_of_pos hq h₂])
    rw [forge h hv];positivity
  exact ⟨hw.open' hl,hw.warm (by simp [rate_eq]) hk,(mul_eq_zero.mp hv'.symm).resolve_left hs.ne',
    by linarith only [ht,mul_le_mul_of_nonneg_right h.strength hb.le],neg_pos.mp hb⟩
end Banker
end Chambers.Portico
