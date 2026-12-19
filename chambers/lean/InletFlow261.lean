import InletMotion261
import InletPrimitive261
/-! A corrected first variation that compares actual returns
    for every shear with an increasing damping function. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
open Rectangle (R)
variable {q B C d T a Y:ℝ} {z:ℝ→Plane} {ρ:ℝ→ℝ} {ψ:Plane→ℝ}
def Agrees (q B t a:ℝ):=0<a ∧ ∀Y,0<Y → Y≠a → 0<drag q B t Y*(Y-a)
theorem agreement (hp:0<1+2*q) (hb:0<B+t):∃ a,Agrees q B t a:=by
  let K:ℝ:=1+2*q
  let S:ℝ:=B+t
  let M:ℝ:=K-B
  let L:=Real.sqrt (M^2+4*K*S)
  have hd:0<4*K*S:=mul_pos (mul_pos (by norm_num) hp) hb
  have hr:L^2=M^2+4*K*S:=Real.sq_sqrt (add_pos_of_nonneg_of_pos (sq_nonneg _) hd).le
  have hl:M<L:=by nlinarith only [hr,hd,show 0≤L from Real.sqrt_nonneg _]
  let a:=(L-M)/(2*S)
  have ha:0<a:=div_pos (sub_pos.mpr hl) (mul_pos two_pos hb)
  have hh:S*a^2+M*a=K:=by
    unfold a;field_simp [show S≠0 from hb.ne'];linarith only [hr]
  refine ⟨a,ha,fun Y hY hn=>?_⟩
  have he:drag q B t Y=(Y-a)*(S+K/(Y*a)):=by
    change M+S*Y-K/Y=_
    field_simp
    linear_combination Y*hh
  rw [he,mul_right_comm]
  exact mul_pos (mul_self_pos.mpr (sub_ne_zero.mpr hn)) (add_pos hb (div_pos hp (mul_pos hY ha)))

def Change (l g:Coeff) (ψ:Plane→ℝ) (ρ:ℝ→ℝ):=
  ∀ {z:ℝ→Plane} {s:ℝ},HasDerivAt z (vel l (z s)) s →
    HasDerivAt (ψ ∘ z) (tr l (z s)*ψ (z s)+wedge (vel g (z s)) (vel l (z s))+ρ (height (z s))*(vel l (z s)).2) s
theorem Change.favors (h:Change (R q B C d t) g ψ ρ) (w:Weight ρ) (ha:Agrees q B t a) (hx:0<x):
    ∃b,Favors (R q B C d t) g x b:=by
  let P:=1+2*q
  let u:=prim P a ρ
  let v:=fun p:Plane=>ψ p-u (height p)
  refine ⟨v (peg x)/x,fun T z hz=>?_⟩
  let L:=fun s=>drag q B t (height (z s))*u (height (z s))
  have hp (s) (hs:s∈Icc 0 T) (hne:height (z s)≠a):0<L s:=by
    have hr:=ha.2 _ (hz.above hs) hne
    have hu:=w.mark (P:=P) ha.1 (hz.above hs) hne
    apply pos_of_mul_pos_left _ (sq_nonneg (height (z s)-a))
    unfold L u;linarith only [mul_pos hr hu]
  refine ⟨v ∘ z,L,?_,?_,?_,?_,?_,?_⟩
  · rw [comp_apply,hz.start,up,div_mul_cancel₀ _ hx.ne']
  · simp only [comp_apply,hz.stop,hz.start]
  · intro s hs
    have ho:=hz.ode s hs
    rw [field_eval] at ho
    have hu:HasDerivAt (u ∘ (height ∘ z)) _ s:=(w.ray (P:=P) ha.1 (hz.above hs)).comp s (hz.rate hs)
    refine ((h ho).sub hu).congr_deriv ?_
    rw [Hit.trace (hz.above hs)]
    simp only [v,L,u,P,comp_apply,FourCycles.wedge,wedge]
    ring
  · intro s hs
    have hv:ContinuousAt (drag q B t) (height (z s)):=by have := (hz.above hs).ne';unfold drag;fun_prop
    exact ((hv.mul (w.ray (P:=P) ha.1 (hz.above hs)).continuousAt).comp (f:=height ∘ z) (hz.rate hs).continuousAt).continuousWithinAt
  · intro s hs
    by_cases he:height (z s)=a
    · simp [L,he,u,prim]
    exact (hp s hs he).le
  obtain ⟨s,hs,he⟩:=hz.moving hx a
  exact ⟨s,hs,hp s hs he⟩
theorem Change.down (h:Change (R q B C d t) g ψ ρ) (w:Weight ρ)
    (hq:0<q) (hb:0<B+t) (hr:Ready (R q B C d t,x)) (hf:D (R q B C d t,x)=0):
    ∃b,fderiv ℝ D (R q B C d t,x) (g,b)<0:=by
  obtain ⟨a,ha⟩:=agreement (show 0<1+2*q by linarith only [hq]) hb
  obtain ⟨b,hb⟩:=h.favors w ha hr.pos
  exact ⟨b,descent hr (by simp [R,vel,hom]) hf (by rw [up];exact hr.pos) hb⟩

def lowerC:Coeff:=![0,0,0,0,0,-1,0,0,0,0,0,0]
theorem decreaseC (hq:0<q) (hb:0<B+t) (hr:Ready (R q B C d t,x)) (hf:D (R q B C d t,x)=0):
    ∃b,fderiv ℝ D (R q B C d t,x) (lowerC,b)<0:=by
  have he:Change (R q B C d t) lowerC (fun _=>0) (fun Y=>(Y-1)^2):=by
    intro z s _
    refine (hasDerivAt_const s (0:ℝ)).congr_deriv ?_
    simp [height,wedge,vel,hom,lowerC]
  exact he.down ⟨by fun_prop,fun _=>sq_nonneg _,fun _ h=>sq_pos_of_ne_zero (sub_ne_zero.mpr h)⟩ hq hb hr hf
end Hit

end Chambers.Sct.Inlet
