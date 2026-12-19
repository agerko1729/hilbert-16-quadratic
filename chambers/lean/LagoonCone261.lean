import LagoonPort261
import HoldControl261

/-! The angular velocity about the active saddle excludes every
    other finite equilibrium of a weak quartet from the guarding rim. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Cut (Sectorial eigen cone lo hi colors)
variable {P:Base}
def swirl (f:Coeff) (p q:Plane):=wedge (q-p) (act (jac f p) (q-p))
theorem fan (P:Base) (p:Plane):swirl P.W (1,0) p= -(p.1-1)^2+P.d*(p.1-1)*p.2+P.a*p.2^2:=by
  simp [swirl,wedge,act,jac,Base.W,SecWeak.S];ring
structure Screen (P:Base):Prop where
  pos:0<P.a
  regular:LeadingRegular P.W
  separate:∀p,vel P.W p=0 → p≠0 → p≠(1,0) → 0<swirl P.W (1,0) p
theorem Screen.turns (h:Screen P) (c:ℝ) (he:eigen P c):P.cubic c≠0:=by
  intro hg
  let w:= -c^2+P.d*c-P.b
  have hx:(1-P.a)*c+P.h-P.d=c*w:=by unfold Base.cubic at hg;unfold w;linear_combination hg
  have hn:w≠0:=by
    intro hz
    apply h.regular (c,1) (by simp)
    rw [hz,mul_zero] at hx
    unfold w at hz
    ext <;>simp [hom,Base.W,SecWeak.S]<;>linarith only [hx,hz]
  have ht:c-P.d≠0:=by
    intro hz
    unfold eigen at he;rw [sub_eq_zero.mp hz] at he
    linarith only [he,h.pos]
  let t:=(c-P.d)/w
  have hT:t≠0:=div_ne_zero ht hn
  have hm:t*w=c-P.d:=div_mul_cancel₀ _ hn
  let p:Plane:=(1+t*c,t)
  have hp:vel P.W p=0:=by
    unfold eigen at he
    ext <;>simp [vel,hom,Base.W,SecWeak.S,p]
    · linear_combination t*he+t^2*hx+t*c*hm
    unfold w at hm;linear_combination t*hm
  have h₁:p≠0:=fun e=>hT (congrArg Prod.snd e)
  have h₂:p≠(1,0):=fun e=>hT (congrArg Prod.snd e)
  have h₃:=h.separate p hp h₁ h₂
  have he':swirl P.W (1,0) p=0:=by
    rw [fan];unfold p;unfold eigen at he;linear_combination -t^2*he
  exact h₃.ne' he'
theorem Screen.sectorial (h:Screen P):Sectorial P:=by
  refine ⟨h.pos,h.turns,?_⟩
  intro K hK p hp he
  by_contra hn
  have hs:=h.separate p he (hK.nonzero hp.1) hn
  obtain ⟨hl,hr,_⟩:=colors h.pos
  have hu:=hl.blocks h.pos (h.turns _ hl) hK (Guard.rim_closure hp)
  have hv:=hr.blocks h.pos (h.turns _ hr) hK (Guard.rim_closure hp)
  have hh:=mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  have h₁:lo P+hi P=P.d:=by unfold lo hi;ring
  have h₂:lo P*hi P= -P.a:=by
    unfold eigen at hl;linear_combination lo P*h₁-hl
  have he:swirl P.W (1,0) p= -((1-(p.1-lo P*p.2))*(1-(p.1-hi P*p.2))):=by
    rw [fan];linear_combination -(p.1-1)*p.2*h₁+p.2^2*h₂
  rw [he] at hs
  exact (neg_nonpos.mpr hh).not_gt hs
end Lagoon
end Chambers.Sct.Inlet
