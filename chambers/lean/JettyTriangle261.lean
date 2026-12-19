import JettyReach261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
abbrev H (v:Space):=v.1.1
abbrev r (v:Space):=v.1.2
abbrev e (v:Space):=v.2
def t (v:Space):=(1-2*H v)⁻¹
def N (v:Space):=(1+H v)/H v
def B (v:Space):=(Real.sqrt (r v^2+4*(1+H v))-r v)/(2*H v)
def g (v:Space):=r v*t v*e v
def R (v:Space):=
  1+(1-H v)*t v^2*r v^2+(1+H v-H v*(1-H v)*t v^2*r v^2)*(1-H v-H v*e v)/(H v*(H v+(1+H v)*e v))
def Q (v:Space) (y x:ℝ):=y*x+g v
def P (v:Space) (y x:ℝ):= -H v*x^2+r v*(e v-1+y)*x+(y-1)*(y-N v+e v*R v)+(1-H v)*g v^2
def edge (v:Space) (y:ℝ):=B v*(1-y/N v)
def flip (v:Space):Space:=((H v,-r v),e v)
def turn (v:Space) (y:ℝ):= -g v/y
structure Basis (v:Space):Prop where
  lo:0<H v
  hi:H v<1/2
  ratio: H v*(1-H v)*t v^2*r v^2<1+H v
structure Wing (v:Space) (l u:ℝ) where
  bot:0<l
  small:l<1
  top:1<u
  saddle:P v u (turn v u)=0
  X:ℝ→ℝ
  cont:ContinuousOn X (Icc l u)
  low:X l=turn v l
  high:X u=turn v u
  pos:∀ y∈Ioo l u,0<Q v y (X y)
  law:∀ y∈Ioo l u,HasDerivAt X (P v y (X y)/Q v y (X y)) y
@[simp] theorem flip_H:H (flip v)=H v:=rfl
@[simp] theorem flip_r:r (flip v)= -r v:=rfl
@[simp] theorem flip_e:e (flip v)=e v:=rfl
@[simp] theorem flip_N:N (flip v)=N v:=rfl
@[simp] theorem flip_t:t (flip v)=t v:=rfl
@[simp] theorem flip_g:g (flip v)= -g v:=by simp [g]
@[simp] theorem flip_R:R (flip v)=R v:=by simp [R]
@[simp] theorem flip_P:P (flip v) y (-x)=P v y x:=by simp [P]
@[simp] theorem flip_Q:Q (flip v) y (-x)= -Q v y x:=by simp [Q,add_comm]
@[simp] theorem flip_turn:turn (flip v) y= -turn v y:=by simp [turn,neg_div]
theorem Basis.reverse (h:Basis v):Basis (flip v):=⟨h.lo,h.hi,by simpa using h.ratio⟩
theorem Basis.den (h:Basis v):0<1-2*H v:=by linarith only [h.hi]
theorem Basis.size (h:Basis v):1<N v:=(lt_div_iff₀ h.lo).mpr (by linarith)
theorem Basis.time (h:Basis v):0<t v:=inv_pos.mpr h.den
theorem Basis.base (h:Basis v):0<B v ∧ H v*(B v)^2+r v*(B v)=N v:=by
  let a:=Real.sqrt (r v^2+4*(1+H v))
  have hp:=h.lo
  have ha:a^2=r v^2+4*(1+H v):=Real.sq_sqrt (by positivity)
  have hb:0≤a:=Real.sqrt_nonneg _
  refine ⟨div_pos (sub_pos.mpr (by change r v<a;nlinarith)) (by positivity),?_⟩
  change H v*((a-r v)/(2*H v))^2+r v*((a-r v)/(2*H v))=(1+H v)/H v
  field_simp
  nlinarith only [ha]
end Chambers.Jetty.Triangle