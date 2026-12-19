import SkiesWaveShape261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
def G (x:Box) (z:ℝ):=(a x-z)*(b x-z)*(c x+z)
def K (p:ℝ) (x:Box):=G x (-t p x)/t p x
def M (p:ℝ) (x:Box) (z:ℝ):=z^2+(T x-t p x)*z+V x/t p x
def G' (x:Box) (z:ℝ):=3*z^2+2*T x*z+S x
def M' (p:ℝ) (x:Box) (z:ℝ):=2*z+T x-t p x
def τ (p:ℝ):=k p+1
def V' (p:ℝ) (x:Box):=2*τ p*V x-2*V x/t p x
def S' (p:ℝ) (x:Box):=2*τ p*S x-3*(T x-t p x)-2*k p*(V x/t p x)
def T' (p:ℝ) (x:Box):=2*τ p*T x-4-r p*(T x-t p x)
def dt (p:ℝ) (x:Box):=τ p*t p x-2
def change (p:ℝ) (x:Box) (z:ℝ):=V' p x+S' p x*z+T' p x*z^2
def da (p:ℝ) (x:Box):= -change p x (a x)/((a x-b x)*(a x+c x))
def db (p:ℝ) (x:Box):=change p x (b x)/((a x-b x)*(b x+c x))
def dc (p:ℝ) (x:Box):=change p x (-c x)/((a x+c x)*(b x+c x))
def drive (p:ℝ) (x:Box):Box:=(da p x,db p x,dc p x)
theorem expansion (x:Box) (z:ℝ):G x z=V x+S x*z+T x*z^2+z^3:=by unfold G V S T;ring
theorem change_eq (p:ℝ) (x:Box) (z:ℝ):change p x z=
    2*τ p*G x z-(1+z)*(2*M p x z+z*M' p x z)-2*p*z*M p x z:=by
  rw [expansion];unfold change V' S' T' M M' τ r k;ring

variable {p:ℝ} {x:Box}
namespace Range
variable (h:Range p x)
include h
theorem lower:1<p*b x:=by
  apply lt_of_mul_lt_mul_right _ h.ap.le
  have he:=h.width;unfold B at he;linarith only [he,h.gap]
theorem taper:2*t p x<c x:=by
  have hp:=h.toBase.aligned
  have hh:=mul_lt_mul_of_pos_left h.outer h.power
  unfold r k T at hp
  apply lt_of_mul_lt_mul_left _ h.kp.le
  unfold k;linarith only [hp,hh,h.lower,h.gap,h.ap,h.time]
theorem pos:0<K p x:=by
  apply div_pos _ h.time
  exact mul_pos (mul_pos (sub_pos.mpr ((neg_neg_of_pos h.time).trans h.ap))
    (sub_pos.mpr ((neg_neg_of_pos h.time).trans h.gap))) (by linarith only [h.taper,h.time])
theorem match₀ (z:ℝ):(z+t p x)*M p x z=G x z+K p x*z:=by
  unfold K M;rw [expansion,expansion];field_simp [h.time.ne'];ring
theorem match₁ (z:ℝ):(z+t p x)*M' p x z=G' x z+K p x-M p x z:=by
  unfold K M M' G';rw [expansion];field_simp [h.time.ne'];ring
theorem align₁:k p*T' p x=r p*dt p x:=by
  have he:=h.aligned
  unfold T' dt τ k r at *;linear_combination -he
theorem ab:0<a x-b x:=sub_pos.mpr h.outer
theorem ac:0<a x+c x:=add_pos h.ap h.cp
theorem bc:0<b x+c x:=add_pos h.gap h.cp
theorem changes:
    da p x*b x*c x+a x*db p x*c x+a x*b x*dc p x=V' p x ∧
    da p x*(b x-c x)+db p x*(a x-c x)-(a x+b x)*dc p x=S' p x ∧
    dc p x-da p x-db p x=T' p x:=by
  unfold da db dc change
  refine ⟨?_,?_,?_⟩ <;>field_simp [h.ab.ne',h.ac.ne',h.bc.ne'] <;>ring
end Range
end Chambers.Skies.Median.Coast.Wave