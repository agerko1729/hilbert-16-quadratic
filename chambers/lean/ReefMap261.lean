import ReefForm261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
abbrev Q (z:Space):=z.1.1
abbrev V (z:Space):=z.1.2
abbrev W (z:Space):=z.2
def T (z:Space):=1+2*Q z
abbrev Site:=Space×ℝ×ℝ
def axis (z:Space):Site:=(z,0,0)
def u (w:Site):=V w.1+w.2.1
def size (w:Site):=W w.1+1+Q w.1-2*u w
def scale (w:Site):=(1-Q w.1)*(u w)^2
def height (w:Site):=size w/scale w
def bend (w:Site):=T w.1/u w-T w.1
def rise (w:Site):=1-Q w.1-bend w+height w*(u w-Q w.1)-W w.1*w.2.1/scale w
def place (w:Site):=raw (Q w.1) (bend w) (rise w) (height w) w.2.2
def G (w:Site):Coeff:=(place w).make
lemma make (w:Site):G w=fieldAt (Q w.1) (bend w) (rise w) (height w) w.2.2:=rfl
@[simp] theorem starts (w:Site):vel (G w) mark=0:=zero
@[simp] theorem speed (w:Site):tr (G w) mark=w.2.2:=trace
@[simp] theorem area (w:Site):det (G w) mark=height w:=determinant
@[simp] theorem up (z:Space):u (axis z)=V z:=add_zero _
structure Ready (w:Site):Prop where
  lo: -(1/2)<Q w.1
  hi:Q w.1<0
  nz:u w≠0
  pos:0<size w
variable {w:Site} {z:Space}
namespace Ready
variable (h:Ready w)
include h
theorem k:0<1-Q w.1:=by linarith only [h.hi]
theorem t:0<T w.1:=by unfold T;linarith only [h.lo]
theorem factor:0<scale w:=mul_pos h.k (sq_pos_of_ne_zero h.nz)
theorem large:0<height w:=div_pos h.pos h.factor
theorem reg:AnalyticAt ℝ G w:=by
  have hb:=h.nz
  have ha:=h.factor.ne'
  unfold G place raw Raw.make rise height bend scale size u T
  unfold scale u at ha
  unfold u at hb
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro j;fin_cases j <;> simp <;> fun_prop (disch:=assumption)
theorem score:(Tests.chart (place w)).score=(V w.1-Q w.1)*W w.1*(T w.1/u w)^2:=by
  change (1-Q w.1)*(1+2*Q w.1)^2*rise w+Q w.1*(1+Q w.1)*(bend w)^2=_
  have he:=h.nz
  have ha:=h.k
  unfold rise bend height scale size T
  field_simp
  unfold u
  ring
theorem numerator:Q w.1+(rise w+bend w+Q w.1-1)/height w=u w-W w.1*w.2.1/size w:=by
  have ha:=h.factor
  have hb:=h.pos
  unfold rise height;field_simp;ring
theorem offset (he:w.2.2=0):Hopf.first (G w) mark=
    -(T w.1/u w*W w.1*w.2.1)/(size w*Real.sqrt (height w)):=by
  rw [make,he,first h.large,h.numerator]
  unfold bend T
  have ha:=h.nz
  have hb:=h.pos
  have hc:=Real.sqrt_pos.mpr h.large
  field_simp;ring
end Ready
end Chambers.Rock.Reef