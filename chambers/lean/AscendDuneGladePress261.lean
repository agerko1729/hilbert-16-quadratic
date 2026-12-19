import AscendDuneGladeTorch261
import AscendDuneLoomApproach261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open FourCycles.Variation (κ b₀ lam)
open Arch.Arc.Loom.Wall (liftE liftJ pace expand expand_act adds)
open Dune.Course (Track Lift)
variable {d:Base} {g:ℝ→Params}
def cost (p:Params) (d:Base):= -|κ p*pace p d|-p.A*liftE p d
structure Opens (p:Params) (d:Base):Prop where
  first:0<p.direction.A
  slope:0<cost p d
  gain:0<liftJ p d

theorem pressed (v:Flight p.flipped) (w:LargerSide p) (h:Opens p d):
    ∃l:Lift v,∃a>0,∀y,0<y→ a*(1+y)≤l.act (turned p d) y:=by
  let r:=pace p d
  have hA:r*p.direction.A=d.1:=div_mul_cancel₀ _ h.first.ne'
  have hh:turned p d=r • turned p (Course.wind p)+(0,κ p*p.k*r-p.A*liftE p d,liftJ p d):=by
    simp only [turned,Course.wind,Bautin.Sky.Press.V,liftE,liftJ,show pace p d=r from rfl,←hA]
    have hv:=w.pos
    ext <;> dsimp <;> field_simp <;> ring
  refine ⟨expand (Course.rear v w) r,min (liftJ p d) (cost p d),lt_min h.gain h.slope,fun y hy=>?_⟩
  rw [hh,adds,expand_act,Course.rear_act v w hy]
  have hv:0≤1/(1+y):=by positivity
  have hu:1/(1+y)≤1:=(div_le_one (by positivity)).mpr (by linarith)

  let B:= -κ p*(p.q^2-(p.q-1/(1+y))^2)
  have hk:|p.q^2-(p.q-1/(1+y))^2|≤1:=by
    have hw:=mul_nonneg (show 0≤1-p.q+1/(1+y) by linarith only [hv,w.right])
      (show 0≤1+p.q-1/(1+y) by linarith only [hu,w.left])
    apply abs_le.mpr
    constructor
    · linarith only [hw,sq_nonneg p.q]
    linarith only [sq_nonneg (p.q-1/(1+y)),mul_self_le_mul_self w.left.le w.right.le]
  have hR: -|κ p*r|≤B*r:=by
    rw [show B*r= -((κ p*r)*(p.q^2-(p.q-1/(1+y))^2)) by unfold B;ring,neg_le_neg_iff]
    exact le_trans (le_abs_self _) (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hk)
  have ht:cost p d≤B*r-p.A*liftE p d:=sub_le_sub_right hR _
  have hd:=mul_le_mul_of_nonneg_right ((min_le_right (liftJ p d) _).trans ht) hy.le
  unfold B at hd
  unfold Course.response Bautin.Sky.Pull.square
  linarith only [hd,min_le_left (liftJ p d) (cost p d)]

theorem Opens.near (w:LargerSide p) (hs:Opens p d):
    ∀ᶠz in 𝓝 (Ascend.base p,d),Opens (fit p z.1) z.2:=by
  have ha:=w.pos
  have hq:=w.left
  have hh:0<(Ascend.base p).1:=ha
  let P:=fun z:Base×Base=>fit p z.1
  let v:Base×Base:=(Ascend.base p,d)
  have hD:ContinuousAt (fun z=>(P z).direction.A) v:=by
    simp only [P,Params.direction,fit,Params.k,v];fun_prop (disch:=positivity)
  have hk:ContinuousAt (fun z=>κ (P z)) v:=by
    simp only [κ,P,fit,Params.R,Params.xNull,v];fun_prop (disch:=positivity)
  have hX:0<(P v).direction.A:=hs.first
  have hc:ContinuousAt (fun z=>pace (P z) z.2) v:=by unfold pace;fun_prop (disch:=positivity)
  have he:ContinuousAt (fun z=>(P z).direction.e) v:=by
    simp only [P,Params.direction,fit,v];fun_prop (disch:=positivity)
  have hj:ContinuousAt (fun z=>(P z).direction.j-b₀ (P z)) v:=by
    simp only [P,Params.direction,b₀,lam,Params.t,fit,v];fun_prop (disch:=positivity)
  have hS:ContinuousAt (fun z=>cost (P z) z.2) v:=by
    change ContinuousAt (fun z:Base×Base=>-|κ (P z)*pace (P z) z.2|-z.1.1*liftE (P z) z.2) v
    unfold liftE;fun_prop
  have hJ:ContinuousAt (fun z=>liftJ (P z) z.2) v:=by unfold liftJ;fun_prop
  filter_upwards [hD.eventually_mem (Ioi_mem_nhds hs.first),
    hS.eventually_mem (Ioi_mem_nhds hs.slope),hJ.eventually_mem (Ioi_mem_nhds hs.gain)] with z ha he hj
  exact ⟨ha,he,hj⟩

theorem passive (h:Track g d a t) (u:Flight (g t).flipped) (hw:LargerSide (g t))
    (he:Opens (g t) d) (hh:∃ᶠx in 𝓝[<] t,Good (g x) ∧ Top (g x)):False:=by
  obtain ⟨l,r,hr,hL⟩:=pressed u hw he
  have hv:=h.flipped hw.pos
  have hT:=l.trend hv (s:=1) (.inl rfl) hr (fun y hy=>by simpa using hL y hy)
  obtain ⟨x,⟨hg,hp⟩,hx⟩:=(hh.and_eventually hT).exists
  have hz:(g x).θ<0:=by unfold Params.θ Params.k;rw [h.q,h.C];exact hw.theta
  exact Arch.Arc.Loom.Wall.empty hg hz hp (l.roof (hg.toSun.flip.large hz) (hv.q x) (hv.C x)
    (fun y hy=>by simpa only [one_mul] using hx y hy))


end Glade

end Chambers.Ascend.Dune
