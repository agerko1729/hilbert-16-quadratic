import SkiesWaveLinked261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
variable {p C R:ℝ} {x y:Box}
def Q (p:ℝ) (x:Box):=k p*(b x+T x-t p x)-2
def δ (p:ℝ) (x:Box):= -t p x*Q p x
def β (p:ℝ) (x:Box):=k p*(a x+t p x)*(c x-t p x)
def ν (p:ℝ) (x:Box):=k p*a x*c x+2*t p x
def I (p:ℝ) (x:Box):=Q p x*a x*c x-ν p x*b x
def hinge (p:ℝ) (x:Box) (z:ℝ):=ν p x*z+Q p x*a x*c x
def M (p:ℝ) (x:Box) (z:ℝ):=(z-b x)*hinge p x z
def M' (p:ℝ) (x:Box) (z:ℝ):=hinge p x z+(z-b x)*ν p x
def V' (p:ℝ) (x:Box):=2*τ p*ν p x*V x+2*V x*Q p x
def S' (p:ℝ) (x:Box):=2*τ p*ν p x*S x-3*I p x+2*k p*V x*Q p x
def T' (p:ℝ) (x:Box):=2*τ p*ν p x*T x-4*ν p x-r p*I p x
def dt (p:ℝ) (x:Box):=τ p*ν p x*t p x-2*δ p x
def change (p:ℝ) (x:Box) (z:ℝ):=V' p x+S' p x*z+T' p x*z^2
def da (p:ℝ) (x:Box):= -change p x (a x)/((a x-b x)*(a x+c x))
def db (p:ℝ) (x:Box):=change p x (b x)/((a x-b x)*(b x+c x))
def dc (p:ℝ) (x:Box):=change p x (-c x)/((a x+c x)*(b x+c x))
def drive (p:ℝ) (x:Box):Box:=(da p x,db p x,dc p x)

theorem total (p:ℝ) (x:Box):β p x+δ p x=ν p x:=by unfold β δ ν Q T;ring
theorem linear (p:ℝ) (x:Box):k p*I p x=k p*(T x-t p x)*ν p x-2*β p x:=by
  unfold I β ν Q T;ring
theorem match₀ (p:ℝ) (x:Box) (z:ℝ):k p*((z+t p x)*M p x z-δ p x*G x z)=
    β p x*z*(z-b x)*(k p*(z+T x+b x)-2):=by
  unfold M hinge G δ β ν Q T;ring
theorem change_eq (p:ℝ) (x:Box) (z:ℝ):change p x z=
    2*τ p*ν p x*G x z-(1+z)*(2*M p x z+z*M' p x z)-2*p*z*M p x z:=by
  rw [expansion];unfold change V' S' T' M M' hinge I τ r k V;ring
theorem align₁ (h:Base p x):k p*T' p x=r p*dt p x:=by
  have hp:=h.aligned
  have h₁:=linear p x
  have h₂:=total p x
  unfold T' dt τ k r at *
  linear_combination -ν p x*hp-(2*p+3)*h₁+2*(2*p+3)*h₂
structure Force (p:ℝ) (x:Box):Prop extends Range p x where
  heavy:1<p
  sign:0≤L p x
namespace Force
variable (h:Force p x)
include h
theorem changes:
    da p x*b x*c x+a x*db p x*c x+a x*b x*dc p x=V' p x ∧
    da p x*(b x-c x)+db p x*(a x-c x)-(a x+b x)*dc p x=S' p x ∧
    dc p x-da p x-db p x=T' p x:=by
  unfold da db dc change
  refine ⟨?_,?_,?_⟩ <;>field_simp [h.ab.ne',h.ac.ne',h.bc.ne'] <;>ring
end Force
end Chambers.Skies.Median.Coast.Wave.Echo