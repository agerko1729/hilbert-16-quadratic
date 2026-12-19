import CorkPressure261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bowing
variable (a:Sheet)
def m:=a.v*a.w
def n:=(1-a.v)*(1-a.w)
def sc (p:Plane):=p.1-a.u*p.2
def bar (p:Plane):=p.1-m a*p.2
def r₀ (t:ℝ):=1+t+a.q*n a
def loc:=point a.u
def height:=bar a (loc a)
def seek (r d e:ℝ):Coeff:=![0,r*(1+d)-a.q*n a,-r*(1+a.u*d)+a.q*a.u*n a,
  a.q+r*e,r-(a.q+r*e)*(m a+a.u),(a.q+r*e)*m a*a.u,
  0,1+d,-1-a.u*d,e,1-e*(m a+a.u),e*m a*a.u]
def model (r:ℝ):Matrix2:=((-a.u,-1),(-r,-1))
variable (r d e:ℝ)
theorem start (t:ℝ):seek a (r₀ a t) 0 0=a.F t:=by
  ext i;fin_cases i <;>simp [seek,r₀,F,B,Δ,C,n,m]<;>ring
theorem axes (p:Plane):(vel (seek a r d e) p).1-r*(vel (seek a r d e) p).2=
    a.q*sc a p*(bar a p-n a):=by simp [vel,hom,seek,sc,bar];ring
theorem terms (p:Plane):(vel (seek a r d e) p).2=p.1-p.2+p.1*p.2+sc a p*(d+e*bar a p):=by
  simp [vel,hom,seek,sc,bar];ring
theorem center:vel (seek a r d e) 0=0 ∧ det (seek a r d e) 0=a.Δ ∧
    tr (seek a r d e) 0=r-r₀ a 0+(r-a.u)*d:=by
  simp [vel,hom,det,tr,seek,Δ,n,r₀];constructor <;>ring
theorem freq (p:Plane) (hp:sc a p=0):tr (seek a r d e) p=tr (seek a r 0 0) p+(r-a.u)*(d+e*bar a p):=by
  unfold sc at hp
  simp [seek,tr,bar]
  linear_combination e*(r-m a)*hp
variable {a} (h:a.Side)
include h
theorem bound:a.u<m a ∧ m a<0 ∧ 0<n a:=by
  refine ⟨h.good.sorted.1.trans ?_,mul_neg_of_neg_of_pos h.split.1 h.split.2.1,
    mul_pos (sub_pos.mpr (h.split.1.trans one_pos)) (sub_pos.mpr h.split.2.2)⟩
  unfold m;linarith only [mul_neg_of_neg_of_pos h.split.1 (sub_pos.mpr h.split.2.2)]
theorem chord:sc a (loc a)=0:=by unfold sc loc point;dsimp;field_simp [h.un.ne];ring
theorem high:(height a-n a)*(-a.u)=(a.v-a.u)*(a.w-a.u):=by
  unfold height bar loc point m n;dsimp;field_simp [h.un.ne];ring
theorem limit:0<height a-n a:=pos_of_mul_pos_left ((high h).symm ▸ mul_pos (sub_pos.mpr h.good.sorted.1) (sub_pos.mpr h.good.sorted.2.2)) (neg_nonneg.mpr h.un.le)
theorem zero:vel (seek a r d e) (loc a)=0:=by
  have hz: (vel (seek a r d e) (loc a)).2=0:=by
    rw [terms,chord h,zero_mul,add_zero]
    unfold loc point;dsimp;field_simp [h.un.ne];ring
  have hv:=axes a r d e (loc a)
  simp only [hz,chord h,mul_zero,zero_mul,sub_zero] at hv
  exact Prod.ext hv hz
theorem pos:det (seek a r d e) (loc a)=a.q*(height a-n a)*(1-a.u):=by
  have hv: (loc a).1=a.u*(loc a).2:=sub_eq_zero.mp (chord h)
  simp [seek,det,height,bar,hv]
  simp only [loc,point];field_simp [h.un.ne];ring
theorem live:0<det (seek a r d e) (loc a):=by
  rw [pos r d e h]
  exact mul_pos (mul_pos h.good.1.1 (limit h)) (sub_pos.mpr (h.un.trans one_pos))
theorem two (hp:vel (seek a r d e) p=0) (hu:sc a p=0):p=0 ∨ p=loc a:=by
  have he:=terms a r d e p
  rw [hp,Prod.snd_zero,hu,zero_mul,add_zero,sub_eq_zero.mp hu] at he
  rcases mul_eq_zero.mp (show p.2*(a.u*(1+p.2)-1)=0 by linarith only [he]) with hk|hk
  · left;exact Prod.ext (by rw [sub_eq_zero.mp hu,hk,mul_zero];rfl) hk
  right
  have hv:p.2=1/a.u-1:=by rw [eq_sub_iff_add_eq,eq_div_iff h.un.ne];linarith only [hk]
  refine Prod.ext ?_ hv
  change p.1=1-a.u;rw [sub_eq_zero.mp hu,hv];field_simp [h.un.ne]
end Sheet.Bowing
end Chambers.Sct.Inlet
