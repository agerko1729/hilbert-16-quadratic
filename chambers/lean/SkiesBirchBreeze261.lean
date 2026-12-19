import SkiesBirchWarm261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Trine
variable {w:Data}
def bud (p:Params):Plane:=(p.A,p.e)
def truck (p:Params) (x:Plane):Patch:=((p.q,p.C),x.1,x.2,Ascend.ceiling p x.1 x.2)
theorem truck_eq {u:Params} (h:Rest u) (he:p.q=u.q) (hh:p.C=u.C):truck p (bud u)=code u:=by
  have hj:=h.ceiling
  unfold Ascend.ceiling Params.t at hj
  unfold truck bud Ascend.ceiling Params.t
  rw [he,hh,hj];rfl
theorem truck_ct (p:Params):Continuous (truck p):=by unfold truck Ascend.ceiling;fun_prop
theorem planted (h:Cool p) (hv:v.Active p) (he:Focused.strength p<5):
    ∀ᶠx in 𝓝 (bud p),let u:=form (truck p x);Cool u∧v.Active u∧Focused.strength u<5:=by
  have hh:=truck_eq h.toRest rfl rfl
  obtain ⟨y,hy,hg⟩:=hv.2.1.opens
  have hf:ContinuousAt (fun z:Patch=>well (form z) y) (code p):=by
    have hb:1+2*(code p).1.1≠0:=h.bank.ne'
    simp only [well,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t,Basin.form]
    fun_prop (disch:=positivity)
  have hd:ContinuousAt (fun z:Patch=>Focused.strength (form z)) (code p):=by unfold Focused.strength Basin.form;fun_prop
  have hw:Tendsto (truck p) (𝓝 (bud p)) (𝓝 (code p)):=hh ▸ (truck_ct p).tendsto _
  filter_upwards [hw.eventually h.spring,hw.eventually (hf.eventually_lt_const hg),
    hw.eventually (v.L_cont.continuousAt.eventually_const_lt hv.2.2.1), hw.eventually (hd.eventually_lt_const he)] with x hx hg hl hu
  have hr:=hx rfl rfl rfl
  exact ⟨hr,⟨hv.1,hr.quay ⟨y,hy,hg⟩,hl,hv.2.2.2⟩,hu⟩
def heat (v:Deck) (p:Params) (z:Plane×ℝ):=put z.2 (v.pin (form (truck p z.1)))
theorem heat_ct {z:Plane×ℝ} (h:v.Active (form (truck p z.1))):ContinuousAt (heat v p) z:=by
  have hr:Deck.Flow (fun _:Plane×ℝ=>v) (fun z=>truck p z.1) z:=
    ⟨continuousAt_const,continuousAt_const,continuousAt_const,((truck_ct p).comp continuous_fst).continuousAt⟩
  have ht:=hr.pin_cont h.2.2.1.ne' h.2.1.q
  have hi:Continuous (fun u:(Coeff×Plane)×ℝ=>put u.2 u.1):=by
    apply Continuous.prodMk _ continuous_fst.snd
    exact SaddleForm.left_cont continuous_fst.fst (by unfold Chart.Tilt.matrix;fun_prop)
  exact hi.continuousAt.comp (f:=fun z:Plane×ℝ=>(v.pin (form (truck p z.1)),z.2)) (ht.prodMk continuousAt_snd)
theorem heat_eq {z:Plane×ℝ} (h:v.Installed (form (truck p z.1)) w):
    heat v p z=((atRate w z.2).f,(atRate w z.2).q):=by
  rw [heat,h.pin_eq,put,weak_move h.h h.weak];rfl
theorem center_zero (h:v.Installed p w):atRate w 0=w:=by
  rw [←(show rate w=0 by rw [rate,←h.h.tq,h.weak,mul_zero]),rt_self]
theorem breeze (h:v.Installed p w) (ht:Cool p) (hg:0≤grade p) (he:Focused.strength p<5):
    ∀ᶠz in 𝓝 (bud p,(0:ℝ)),let u:=form (truck p z.1);Cool u∧v.Active u∧Focused.strength u<5∧Safe (heat v p z):=by
  have hh:=truck_eq ht.toRest rfl rfl
  have hr:v.Installed (form (truck p (bud p))) w:=by rw [hh];exact h
  have hu:heat v p (bud p,0)=(w.f,w.q):=by rw [heat_eq (z:=(bud p,0)) hr,center_zero h]
  have hv:=warm h (clean h ht hg he).nocircuit he
  rw [←hu] at hv
  filter_upwards [continuousAt_fst.eventually (planted ht h.active he),(heat_ct (z:=(bud p,0)) hr.active).eventually hv]
    with z hz hk using ⟨hz.1,hz.2.1,hz.2.2,hk⟩
end Chambers.Skies.Median.Haven.Birch