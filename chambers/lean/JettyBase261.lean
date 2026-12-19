import JettyTriangle261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
variable (h:Basis v)
def lag (v:Space):=r v*t v
def err (v:Space) (y:ℝ):=r v*edge v y+(y-1)*R v+(1-H v)*lag v*g v+B v/N v*lag v
def accel (v:Space) (y x:ℝ):= -H v*(x+edge v y)+r v*(e v-1+y)+B v*y/N v
def rest (v:Space) (a:ℝ):=R v+lag v*g v*((1-H v)*a+H v*a^2)-r v*lag v*a
namespace Basis
include h
theorem factor:H v*N v=1+H v:=mul_div_cancel₀ _ h.lo.ne'
theorem stick:(1-2*H v)*lag v=r v:=by
  have hp:=h.den.ne';unfold lag t;field_simp
theorem restore (hy:0<y):P v y (turn v y)=(y-1)*(y-N v+e v*rest v y⁻¹):=by
  have hh:=h.stick
  unfold P turn rest
  change -H v*(-(lag v*e v)/y)^2+r v*(e v-1+y)*(-(lag v*e v)/y)+(y-1)*(y-N v+e v*R v)+
    (1-H v)*(lag v*e v)^2=(y-1)*(y-N v+e v*(R v+lag v*(lag v*e v)*((1-H v)*y⁻¹+H v*(y⁻¹)^2)-r v*lag v*y⁻¹))
  rw [←hh];field_simp;ring
theorem peak (i:Wing v l u):u=N v-e v*rest v u⁻¹:=by
  have hv:=i.saddle
  rw [h.restore (zero_lt_one.trans i.top),mul_eq_zero] at hv
  linarith only [hv.resolve_left (sub_pos.mpr i.top).ne']
theorem slope:2*H v*B v+r v<B v:=by
  have hm: H v*(1-H v)*(lag v)^2<1+H v:=by unfold lag;convert h.ratio using 1;ring
  have he: H v*(lag v)^2+r v*lag v<N v:=by
    rw [←h.stick,←mul_lt_mul_iff_right₀ h.lo,h.factor];linarith only [hm]
  have hv:lag v<B v:=by
    by_contra! hn
    have hr:0≤r v:=by rw [←h.stick];exact (mul_pos h.den (h.base.1.trans_le hn)).le
    have hh:=add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.base.1.le hn 2) h.lo.le)
      (mul_le_mul_of_nonneg_left hn hr)
    rw [h.base.2] at hh;exact he.not_ge hh
  linarith only [mul_lt_mul_of_pos_left hv h.den,h.stick]
theorem tilt:0<B v+r v*(N v-1):=by
  have hy:0<H v*B v+r v:=pos_of_mul_pos_left (by nlinarith only [h.base.2,h.size]) h.base.1.le
  have hu: H v*(N v-1)=1:=by linarith only [h.factor]
  apply pos_of_mul_pos_right _ h.lo.le
  rw [mul_add,mul_left_comm (H v),hu,mul_one];exact hy
theorem aiming (x y:ℝ):P v y x+B v/N v*Q v y x=
    accel v y x*(x-edge v y)+e v*err v y:=by
  have hx:0<N v:=zero_lt_one.trans h.size
  have hz:(1+H v)*B v^2/N v=H v*B v^2:=by rw [←h.factor];field_simp
  have he:(1-y/N v)*(-H v*B v^2-r v*B v+N v+y*((1+H v)*B v^2/N v+r v*B v-N v))=0:=by
    rw [hz,h.base.2,sub_self,mul_zero,add_zero];linear_combination -(1-y/N v)*h.base.2
  unfold P Q accel err edge g lag
  field_simp at he ⊢
  linear_combination he
end Basis
end Chambers.Jetty.Triangle