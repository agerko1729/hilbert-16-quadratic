import SkiesLarchBright261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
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

namespace Dent
open Bautin.Sky (Flight Lee)
open Dune.Course (Lift)
variable {t:ℝ}
theorem safe (ht:0<t) (h:Sap v (step p t)):¬Nonempty (Flight p):=by
  rintro ⟨u⟩
  have ha:0<p.A:=h.tree.pos
  let l:=swell u ha
  obtain ⟨x,hx⟩:=bright u ha ht
  obtain ⟨w,hw⟩:=l.lee h.tree.toRest.toSun rfl hx
  let b:=h.tree.bay h.toGrove.opens
  apply Dune.no_lee b (h.tree.finite h.toGrove.opens) h.trunk w
  apply pos_of_mul_pos_left _ h.tree.pos.le
  change 0<(w.path (vertex (step p t)).2-(vertex (step p t)).1)*(vertex (step p t)).2
  rw [←w.span_eq _ h.tree.pos,w.span_run,←evalu,b.zero,Prod.snd_zero,sub_zero,hw,run_eq]
  change 0<Flight.run p (l.left x p.A) p.A
  simpa [l,Lift.left,Bautin.Sky.Pull.edited,swell,cut] using u.run_pos ha
@[simp] theorem step_zero (p:Params):step p 0=p:=by simp [step]
theorem step_add (p:Params) (x y:ℝ):step (step p x) y=step p (x+y):=by
  unfold step;congr 1 <;>ring
theorem under (ht:0<t) (h:Sap v p):¬Nonempty (Flight (step p (-t))):=
  safe ht (show Sap v (step (step p (-t)) t) by rwa [step_add,neg_add_cancel,step_zero])
def rate (p:Params):=p.A*(1+p.A)
theorem rate_pos (h:Bank p):0<rate p:=mul_pos h.pos (add_pos zero_lt_one h.pos)
theorem step_grade (p:Params) (x:ℝ):grade (step p x)=grade p + rate p*x:=by
  simp only [grade,step,rate,Shelf.red,Shelf.power,Params.θ,Params.k,Params.t];ring
theorem step_weak (h:Bank p) (x:ℝ):(step p x).j=Ascend.ceiling (step p x) (step p x).A (step p x).e:=by
  have he:=h.ceiling
  unfold Ascend.ceiling Params.t at he
  simp only [step,Ascend.ceiling,Params.t]
  linear_combination -he
def drop (v:Deck) (z:Patch) (t:ℝ):=code (step (form z) (-v.adjust t))
theorem drop_ct (v:Deck):Continuous (uncurry (drop v)):=by
  have hh:Continuous v.adjust:=continuous_iff_continuousAt.mpr fun t=>(v.adjust_reg t).continuousAt
  unfold uncurry drop step code Basin.form Ascend.base;dsimp;fun_prop
@[simp] theorem drop_zero (v:Deck) (z:Patch):drop v z 0=z:=by rw [drop,v.adjust_zero,neg_zero,step_zero];rfl
theorem drop_fit {z:Patch} (h:v.fit (form z)) (t:ℝ):(v.lower t).fit (form (drop v z t)):=by
  refine ⟨h.1,?_⟩
  change _=(form z).C+ -v.adjust t
  rw [Deck.adjust,h.2];ring
end Dent
end Chambers.Skies.Median.Haven.Larch