import SkiesCoastHead261

/-! Gap coordinates for simultaneous motions of the three
unmarked roots of a field on the trace-zero wall. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Chart Wheel
abbrev Box:=ℝ×Plane
def a (x:Box):=x.1
def b (x:Box):=x.2.1
def c (x:Box):=x.2.2
def k (p:ℝ):=p+1
def r (p:ℝ):=2*p+3
def V (x:Box):=a x*b x*c x
def S (x:Box):=a x*b x-(a x+b x)*c x
def T (x:Box):=c x-a x-b x
def t (p:ℝ) (x:Box):=(k p*T x+2)/r p
def L (p:ℝ) (x:Box):=t p x*(p+S x/V x)-1
def B (p:ℝ) (x:Box):=p*a x*b x-a x-b x
def data (p C:ℝ) (x:Box):=cut (k p) C (C*(c x-1)) (C*b x) (C*a x)
def point (w:Data):Box:=(Median.a w/w.C,Median.b w/w.C,u w/w.C)
structure Base (p:ℝ) (x:Box):Prop where
  power:0<p
  gap:0<b x
  outer:b x<a x
  side:1<c x
structure Range (p:ℝ) (x:Box):Prop extends Base p x where
  time:0<t p x
  width:0<B p x
variable {p C:ℝ} {x:Box} {w:Data}
theorem back (h:w.Roots) (ht:Weak w):data (w.k-1) w.C (point w)=w:=by
  unfold data k point a b c u
  simp only [sub_add_cancel,mul_div_cancel₀ _ h.hC.ne',mul_sub,mul_one,add_sub_cancel_left]
  exact weak_id h ht
theorem base (h:w.Roots):Base (w.k-1) (point w):=by
  exact ⟨sub_pos.mpr h.k,div_pos (posB h) h.hC,div_lt_div_of_pos_right (b_lt h) h.hC,
    (one_lt_div h.hC).mpr (lt_add_of_pos_right _ h.v)⟩
namespace Base
variable (h:Base p x)
include h
theorem kp:0<k p:=add_pos h.power zero_lt_one
theorem rp:0<r p:=by unfold r;linarith only [h.power]
theorem ap:0<a x:=h.gap.trans h.outer
theorem cp:0<c x:=zero_lt_one.trans h.side
theorem vp:0<V x:=mul_pos (mul_pos h.ap h.gap) h.cp
theorem roots (hc:0<C):(data p C x).Roots:=by
  exact ⟨lt_add_of_pos_left _ h.power,add_lt_add_right (mul_lt_mul_of_pos_left h.outer hc) _,
    lt_add_of_pos_right _ (mul_pos hc h.gap),hc,mul_pos hc (sub_pos.mpr h.side)⟩
theorem weak (hc:0<C):Weak (data p C x):=cut_weak (h.roots hc)
theorem aligned:r p*t p x=k p*T x+2:=mul_div_cancel₀ _ h.rp.ne'
theorem idH (hc:0<C):H (data p C x)= -C*t p x:=by
  have hv:=H_val (h.roots hc)
  unfold data at hv
  rw [cut_a,cut_b] at hv
  change (2*k p+1)*H (data p C x)=k p*(C*a x+C*b x-(C+C*(c x-1)))-2*C at hv
  apply mul_left_cancel₀ h.rp.ne'
  have he:=h.aligned
  simp only [r,k,T] at he hv ⊢
  linear_combination hv+C*he
theorem idL (hc:0<C):Median.L (data p C x)=L p x:=by
  rw [Median.L,h.idH hc]
  unfold J data;rw [cut_a,cut_b]
  change _*(1/(C*b x)-(k p-1)/C-1/(C+C*(c x-1))+1/(C*a x))-1=_
  rw [show C+C*(c x-1)=C*c x by ring]
  unfold L k V S;field_simp [h.ap.ne',h.gap.ne',h.cp.ne'];ring
omit h in
theorem idB (p C:ℝ) (x:Box):bar (data p C x)=C^2*B p x:=by
  unfold bar data;rw [cut_a,cut_b]
  change (k p-1)*(C*a x)*(C*b x)-C*(C*a x+C*b x)=_
  unfold B k;ring
end Base
end Chambers.Skies.Median.Coast.Wave