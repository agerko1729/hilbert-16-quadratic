import PorticoPennFall261
import PorticoPennFlow261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Penn
open Data (a b c d H R P score two)
variable {u z:Data} {r s K J l:ℝ}
def other (u:Data) (r:ℝ):=c u/(a u*r)
lemma sides (hv:P u r=0) (ha:0<a u) (hc:c u<0) (hr:0<r):Data.Split u (other u r) r:=by
  have hn:other u r<0:=div_neg_of_neg_of_pos hc (mul_pos ha hr)
  have hh:other u r*(a u*r)=c u:=div_mul_cancel₀ _ (mul_pos ha hr).ne'
  have hb:b u= -a u*(other u r+r):=by apply mul_left_cancel₀ hr.ne';unfold P at hv;linear_combination hh+hv
  exact ⟨hn.trans hr,Prod.ext (Prod.ext rfl hb) (Prod.ext (show c u=a u*other u r*r by linarith only [hh]) rfl)⟩
structure Trace where
  K:ℝ
  J:ℝ
  U:ℝ→ℝ
  V:ℝ→ℝ
  hk:K≠0
  hj:J<0
namespace Trace
variable {T:Trace}
def here (T:Trace) (t:ℝ):=box T.K T.J (T.U t) (T.V t)
def left (T:Trace) (t:ℝ):=other (T.here t) (T.U t)
def Step (T:Trace) (t s:ℝ):=0<s ∧ 0<T.U t ∧ T.V t≠0 ∧ T.U t≠T.V t ∧
    HasDerivAt T.U (W s (T.U t)) t ∧ HasDerivAt T.V (W s (T.V t)) t
lemma Step.lock (h:T.Step t s):Lock T.K T.J (T.U t) (T.V t) (T.here t):=Penn.lock h.2.1.ne' h.2.2.2.1
lemma Step.ode (h:T.Step t s):HasDerivAt T.here (s • two (T.here t) (T.U t) (T.V t)) t:=
  motion h.2.2.2.2.1 h.2.2.2.2.2 h.2.2.2.1 h.2.1.ne'
lemma Step.da (h:T.Step t s):
    HasDerivAt (a ∘ T.here) (s*(a (T.here t)*((T.U t)^2+(T.V t)^2+4*T.U t*T.V t+1)-c (T.here t))) t:=h.ode.fst.fst
lemma Step.preserve (h:T.Step t s) (he:score (T.here t)≤0)
    (hf:∃ᶠr in 𝓝[<] t,0<a (T.here r) ∧ Data.Open (T.here r)):
    0<a (T.here t) ∧ Data.Open (T.here t):=by
  have hh:=h.lock
  have hR:R (T.here t) (T.U t)<0:=hh.2.2.1.trans_lt (mul_neg_of_neg_of_pos T.hj (by positivity))
  have hP:P (T.here t) (T.V t)≠0:=hh.2.1.trans_ne (mul_ne_zero T.hk h.2.2.1)
  have hp:=hf.mono fun _ g=>g.1
  have ha:0<a (T.here t):=by
    apply (Ridge.Trail.limit h.da.continuousAt hp).lt_of_ne'
    intro hz
    change a (T.here t)=0 at hz
    have hc:c (T.here t)<0:=by
      unfold score at he
      rw [hz,zero_add] at he
      refine he.lt_of_ne ?_
      intro hy
      have hu:=hh.1
      unfold P at hu hP
      rw [hz,hy,zero_mul,zero_add,add_zero] at hu hP
      exact hP (by rw [(mul_eq_zero.mp hu).resolve_right h.2.1.ne',zero_mul])
    apply Ridge.Trail.touch (G:=a ∘ T.here) hp _ hz
    rw [h.da.deriv,hz,zero_mul,zero_sub];exact mul_pos h.1 (neg_pos.mpr hc)
  have hc:c (T.here t)<0:=by unfold score at he;linarith only [ha,he]
  have hl:T.left t<0:=div_neg_of_neg_of_pos hc (mul_pos ha h.2.1)
  have hk:Data.Split (T.here t) (T.left t) (T.U t):=sides hh.1 ha hc h.2.1
  have hU:=h.2.2.2.2.1
  have hV:=h.2.2.2.2.2
  have ht:∀ᶠr in 𝓝 t,Data.Split (T.here r) (T.left r) (T.U r):=by
    filter_upwards [hU.continuousAt.eventually_const_lt h.2.1,
      (hU.continuousAt.sub hV.continuousAt).eventually_ne (sub_ne_zero.mpr h.2.2.2.1),
      h.da.continuousAt.eventually_const_lt ha,h.ode.continuousAt.snd.fst.eventually_lt_const hc] with r hr hh ha hc
    exact sides (Penn.lock hr.ne' (sub_ne_zero.mp hh)).1 ha hc hr
  have hL:DifferentiableAt ℝ T.left t:=
    h.ode.differentiableAt.snd.fst.div (h.da.differentiableAt.mul hU.differentiableAt) (mul_pos ha h.2.1).ne'
  obtain ⟨h₁,h₂⟩:=curve h.ode hL.hasDerivAt
  have hj:∃ᶠr in 𝓝[<] t,0<R (T.here r) (T.left r):=
    (hf.and_eventually (ht.filter_mono nhdsWithin_le_nhds)).mono fun _ g=>pos_of_mul_pos_right (g.2.criterion.mp g.1.2).1 g.1.1.le
  refine ⟨ha,hk.criterion.mpr ⟨mul_pos ha ((Ridge.Trail.limit h₂.continuousAt hj).lt_of_ne' ?_),mul_neg_of_pos_of_neg ha hR⟩⟩
  intro hz
  apply Ridge.Trail.touch hj _ hz
  rw [h₂.deriv]
  apply driven hk ha hl h.2.1 hz hR hh.zero (fun he=>hP (by rw [he,hk.factor];ring)) h.1
  exact h₁.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (ht.mono fun _ h=>by dsimp;rw [h.factor];ring))
def Ready (u:Data):=0<a u ∧ Data.Open u
lemma sure (hh:∀t∈Icc x y,∃s,T.Step t s) (hi:Ready (T.here x)) (hn:∀t∈Icc x y,score (T.here t)≤0):
    ∀t∈Icc x y,Ready (T.here t):=by
  have hc:Continuous a:=by unfold a;fun_prop
  refine Data.suggest hi ?_ (fun _ h=>(hc.continuousAt.eventually_const_lt h.1).and h.2.near) ?_
  · intro t ht;obtain ⟨_,h⟩:=hh _ ht;exact h.ode.continuousAt.continuousWithinAt
  intro t ht hf
  obtain ⟨_,h⟩:=hh _ ⟨ht.1.le,ht.2⟩
  exact h.preserve (hn _ ⟨ht.1.le,ht.2⟩) hf
end Trace
end Penn
end Chambers.Portico
