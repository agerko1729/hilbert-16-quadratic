import AscendDuneArchFlow261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}
def boost (p:Params) (v:ℝ):Base:=((V p).1,(V p).2.1-squeeze p-v,(V p).2.2+p.A*v)
@[simp] theorem boost_zero (p:Params):boost p 0=breeze p:=by simp [boost,breeze]
def rate (p:Params):=p.k*(p.θ-p.β)/p.A
def sweep (p:Params) (A B:ℝ→ℝ) (x:ℝ):=point p (A x) (B x)
variable {A B v:ℝ→ℝ}
theorem sweep_lo (h:Sun p) (ha:0<A t) (hb:0<B t) (ht:p.θ<0):Channel.Lane (sweep p A B t):=
  lane h ha hb ht
theorem boost_force (p:Params) (v y:ℝ):power p (boost p v) y= -squeeze p*y+v*(p.A-y):=by
  unfold power boost;ring
set_option maxHeartbeats 1600000 in
theorem boosted (h:Sun p) (ha:0<A t) (hr:0<speed t) (hk:Shelf.room p (A t)≠0)
    (hA:ContDiffAt ℝ 1 A t) (hS:ContDiffAt ℝ 1 speed t)
    (hd:HasDerivAt A (speed t*(Shelf.room p (A t)/(1+A t))) t)
    (he:HasDerivAt B (speed t*(p.k*(p.θ-B t)/(A t)+v t)) t):
    Local (sweep p A B) speed (fun x=>boost (sweep p A B x) (v x)) t:=by
  let g:=sweep p A B
  let d:=boost (g t) (v t)
  have hp:Sun (g t):=sun h ha
  have hv:(g t).β=B t:=(zeros h ha).2
  have hq:=h.left
  have hl:0<1-p.q:=h.k_pos
  have hb:0<1+A t:=by positivity
  have h₀:d.1=Shelf.room p (A t)/(1+A t):=Shelf.step (g t)
  have hj:Ascend.ceiling (g t) (g t).A (g t).e=(g t).j:=by simp [g,sweep,point,chart,Shelf.form,Ascend.ceiling,Params.t]
  refine ⟨hp,?_,rfl,hj,hA,hS⟩
  change Track g d (speed t) t
  have he':HasDerivAt (fun x=>(g x).e) (speed t*d.2.1) t:=by
    apply (((hd.const_sub 1).const_mul (p.C+(1+p.q)*p.t^2)).fun_sub he).congr_deriv
    simp only [d,boost,squeeze,Ascend.score,hv,V,Params.direction]
    simp only [g,sweep,point,chart,Shelf.form,Shelf.room,Params.θ,Params.k,Params.t]
    field_simp;ring
  refine ⟨fun _=>rfl,fun _=>rfl,h₀.trans_ne (div_ne_zero hk hb.ne'),hr,?_,he',?_⟩
  · rw [h₀];exact hd
  have hw:=((hd.fun_mul ((hd.const_mul p.C).fun_add he')).const_sub ((1+p.q)*p.t^2)).add_const 0
  apply hw.congr_deriv
  simp only [d,boost,squeeze,Ascend.score,hv,V,Params.direction,b₀,lam]
  simp only [g,sweep,point,chart,Shelf.form,Shelf.room,Params.θ,Params.k,Params.t]
  field_simp;ring
end Arch
end Chambers.Ascend.Dune
