import ReefCover261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Base
variable {x:Site}
def a (x:Site):=Q x.1
def b (x:Site):=V x.1
def c (x:Site):=W x.1
def h (x:Site):=x.2.1
def t (x:Site):=x.2.2
def run (x:Site):=fieldAt (a x) (b x) (c x) (h x) (t x)
def j (x:Site):=(1+2*a x)/(1+2*a x+b x)
def r (x:Site):=(1-a x)*(j x)^2
def v (x:Site):=h x*r x+2*j x-1-a x
def e (x:Site):=(1-a x-b x+h x*(j x-a x)-c x)*r x/v x
def pack (x:Site):Site:=(((a x,j x-e x),v x),e x,t x)
def test (x:Site):=(1-a x)*(1+2*a x)^2*c x+a x*(1+a x)*(b x)^2
structure Valid (x:Site):Prop where
  lo: -(1/2)<a x
  hi:a x<0
  large:0<h x
  nz:1+2*a x+b x≠0
@[simp] theorem rule (x:Site):u (pack x)=j x:=sub_add_cancel ..
namespace Valid
variable (hk:Valid x)
include hk
theorem ratio:0<1+2*a x:=by linarith only [hk.lo]
theorem value:j x≠0:=div_ne_zero hk.ratio.ne' hk.nz
theorem step:0<r x:=mul_pos (by linarith only [hk.hi]) (sq_pos_of_ne_zero hk.value)
theorem base:size (pack x)=h x*r x:=by
  unfold size
  rw [rule]
  change v x+1+a x-2*j x=_
  unfold v;ring
theorem active:Ready (pack x):=⟨hk.lo,hk.hi,by rw [rule];exact hk.value,by rw [hk.base];exact mul_pos hk.large hk.step⟩
theorem fixHeight:height (pack x)=h x:=by
  rw [height,hk.base,scale,rule]
  exact mul_div_cancel_right₀ _ hk.step.ne'
theorem fixBend:bend (pack x)=b x:=by
  rw [bend,rule]
  change (1+2*a x)/j x-(1+2*a x)=_
  have ha:=hk.nz
  have hb:=hk.ratio
  unfold j;field_simp;ring
theorem fixRise (hg:v x≠0 ∨ 1-a x-b x+h x*(j x-a x)=c x):rise (pack x)=c x:=by
  rw [rise,hk.fixBend,hk.fixHeight,scale,rule]
  change 1-a x-b x+h x*(j x-a x)-v x*e x/r x=_
  unfold e
  rcases hg with hg|hg
  · have ha:=hk.step
    field_simp;ring
  rw [hg,sub_self,zero_mul,zero_div,mul_zero,zero_div,sub_zero]
theorem works (hg:v x≠0):G (pack x)=run x:=by
  rw [make,hk.fixBend,hk.fixHeight,hk.fixRise (.inl hg)];rfl
theorem stable:∀ᶠ y in 𝓝 x,Valid y:=by
  have ha:ContinuousAt a x:=by unfold a;fun_prop
  have hb:ContinuousAt h x:=by unfold h;fun_prop
  have hc:ContinuousAt (fun x=>1+2*a x+b x) x:=by unfold a b;fun_prop
  filter_upwards [ha.eventually_const_lt hk.lo,ha.eventually_lt_const hk.hi,hb.eventually_const_lt hk.large,hc.eventually_ne hk.nz] with y a b c d
  exact ⟨a,b,c,d⟩
theorem keep (hg:v x≠0):ContinuousAt pack x:=by
  have ha:=hk.nz
  unfold pack e v r j a b c h t at *
  fun_prop (disch:=assumption)
end Valid
end Base
end Chambers.Rock.Reef