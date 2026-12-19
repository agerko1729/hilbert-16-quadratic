import TridentBox261
import AscendBasinParcel261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Trident
open FourCycles Confinement One.Stable Ascend
open Offset (Raw)
open Chambers.Affine (sizes)
open Bautin (model)
variable {p:Params} {m:Plane}
open Ascend.Basin (Area axis_zero)
open FourCycles.Oblique (NegativeFrame)
variable (s:NegativeFrame p)

open Ascend.Basin (code Patch)
def G (p:Params):=p.j+Oblique.f p (Oblique.plus p)*(1-p.A+p.q*Oblique.f p (Oblique.plus p))-Oblique.plus p*p.A*p.t
def Y (p:Params) (z:Plane):=z.1-Oblique.plus p*z.2-Oblique.f p (Oblique.plus p)
def top (p:Params):= -Oblique.f p (Oblique.plus p)/Oblique.plus p
theorem names (hc:0<p.C):G p=Oblique.G p s.r ∧ top p=crest s ∧ ∀ z,Y p z=(tilt s z).2:=by
  simp only [G,top,Y,←choose_plus s hc,Oblique.G,negSign,crest,tilt,Oblique.chart]
  refine ⟨by ring,by trivial,fun z=>by ring⟩

variable (h:Area p) (hq:p.q<0)
include h hq
theorem cont_data (z:Plane):
    ContinuousAt (fun v:Patch=>G (Basin.form v)) (code p) ∧
    ContinuousAt (fun v:Patch=>top (Basin.form v)) (code p) ∧
    ContinuousAt (fun v:Patch×Plane=>Y (Basin.form v.1) v.2) (code p,z):=by
  obtain ⟨s⟩:=Oblique.negative_frame h.low hq h.theta
  have hk:2*p.k≠0:=mul_ne_zero two_ne_zero h.k_pos.ne'
  have hc:1+2*p.q≠0:=h.bank.ne'
  have hd:Oblique.c p (Oblique.plus p)≠0:=by rw [←choose_plus s (h.negative_C hq)];exact s.det.ne
  have he:Oblique.plus p≠0:=by rw [←choose_plus s (h.negative_C hq)];exact s.positive.ne'
  have hr:ContinuousAt (fun v:Patch=>Oblique.plus (Basin.form v)) (code p):=by
    unfold Oblique.plus Oblique.disc Params.k Basin.form;fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero hy (pow_ne_zero _ hx))
  have hf:ContinuousAt (fun v:Patch=>Oblique.f (Basin.form v) (Oblique.plus (Basin.form v))) (code p):=by
    unfold Oblique.f Oblique.c;dsimp only [Basin.form] at hr ⊢;fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero hy (pow_ne_zero _ hx))
  refine ⟨?_,hf.neg.div hr he,?_⟩
  · unfold G Params.t
    dsimp only [Basin.form] at hr hf ⊢
    fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero hy (pow_ne_zero _ hx))
  exact (continuousAt_snd.fst.sub ((hr.comp_of_eq (continuousAt_fst (p:=(code p,z))) rfl).mul continuousAt_snd.snd)).sub (hf.comp_of_eq (continuousAt_fst (p:=(code p,z))) rfl)

theorem vicinity : ∀ᶠ v:Patch in 𝓝 (code p), LeastSide (Basin.form v) ∧ 0<(Basin.form v).C:=by
  have hx:1+2*p.q≠0:=h.bank.ne'
  have hy:1-p.q≠0:=h.k_pos.ne'
  have hf:ContinuousAt (fun v:Patch=>(Basin.form v).θ) (code p):=by
    unfold Params.θ Params.k Basin.form;fun_prop (disch:=first | assumption | positivity | exact mul_ne_zero hy (pow_ne_zero _ hx))
  filter_upwards [continuousAt_snd.fst.eventually_const_lt h.pos,
    continuousAt_fst.fst.eventually_const_lt h.low,continuousAt_fst.fst.eventually_lt_const hq,
    hf.eventually_const_lt h.theta,continuousAt_fst.snd.eventually_const_lt (h.negative_C hq)] with v a b c d e
  exact ⟨⟨a,b,c,d⟩,e⟩
end Chambers.Trident