import AscendDunePlateauPlatform261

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


namespace Plateau
open Arch.Arc
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index
open Arch
open Arch.Knit (Key stem put rail raise Graph)
open FourCycles.Confinement (Signed)
local notation "DN"=>Arch.Knit.D

def Valid (w:Row):= (Head (param w.1) ∧ w.2=0) ∨
    ∃m,Cross (param w.1) m w.2 ∧ deriv (Δ (param w.1) m) w.2=0
theorem frame_eq (w:Row):Knit.frame (vars w)=w.1:=rfl
theorem key_base (p:Params) (x:ℝ):key (codeP p,x)=loc p x:=rfl
theorem read_cont (p:Params):Continuous (read p):=key_cont.prodMk (continuous_fst.snd.snd.fst.sub continuous_const)
theorem read_zero (p:Params):read p (codeP p,0)=(loc p 0,0):=by
  change (loc p 0,p.e-p.e)=(loc p 0,0)
  rw [sub_self]
namespace Platform
variable (j:Platform p)
include j in
theorem vars_zero:vars (codeP p,0)=Knit.origin (stem p):=by
  rw [←Knit.put_stem j.u.weak.rest];rfl
theorem sees:∀ᶠw:Row in 𝓝 (codeP p,0),Valid w →
    rail j.G.Y (vars w).1=0 ∧ raise j.G.Y (vars w).1=(vars w).2:=by
  have hd:=j.u.behaves j.H j.G
  rw [←j.vars_zero] at hd
  have ht:Tendsto (fun w:Row=>Knit.key w.1) (𝓝 (codeP p,0)) (𝓝 (stem p)):=
    (show Continuous (fun w:Row=>Knit.key w.1) by unfold Knit.key;fun_prop).tendsto _
  let h:=j.u.weak
  have hy:0<(j.u.mark (codeP p)).2:=by rw [j.u.point];exact h.pos
  have hp:Good (param (codeP p)):=by simpa using h.toGood
  have hk:ContinuousAt (fun w:Row=>w.1) (codeP p,0):=continuousAt_fst
  filter_upwards [hk.eventually hp.near,hk.eventually j.u.solved,
    hk.eventually (j.u.reg.continuousAt.snd.eventually_mem (Ioi_mem_nhds hy)),
    ht.eventually (coeff j.u j.H j.G),ht.eventually (j.u.identity j.H),vars_cont.continuousAt.eventually hd]
    with w hg hz hy hG hD hB hw
  rcases hw with ⟨u,he⟩|⟨m,hx,he⟩
  · have hp:=hg.rest u.zero
    have hr:Twig.Design.pressure (Knit.key w.1)=0:=by
      have hz:Knit.key w.1=stem (param w.1):=rfl
      rw [hz,Twig.Design.pressure,Twig.Design.base,Knit.put_stem hp,Shelf.recover,hp.grade,u.score]
    have hh:w.1.2.2.2=0:=by
      have hv:=congrArg (fun k:Shelf.Site=>k.2.2.2) (Knit.put_stem hp)
      rw [Shelf.record] at hv;exact hv.symm
    simp only [vars,he,hh,hG,hD,hr,raise,zero_mul,mul_zero,zero_pow (by decide:2≠0),and_self]
  have hm:m=j.u.mark w.1:=hg.toSun.upper_eq hg.pure hy hz hx.pos hx.zero
  rw [hm] at hx he
  obtain ⟨hq,hd⟩:=hB hx.ray.pos
  exact ⟨(hd hx).mp he,hq.mp hx⟩
theorem fit:∀ᶠw:Row in 𝓝 (codeP p,0),Valid w → j.pack (key w)=w.1:=by
  have hd:=j.detects
  rw [←read_zero] at hd
  filter_upwards [j.sees,(read_cont p).continuousAt.eventually hd] with w hs hD hw
  obtain ⟨he,hf⟩:=hs hw
  have hr:equation p j.G.Y (read p w)=0:=by rw [equation,Function.comp_apply,read_eq];exact he
  have hk:j.E (key w)=(read p w).2:=hD hr
  have hy:j.row (key w)=(vars w).1:=by rw [row,hk];exact read_eq p w
  rw [pack,lift,hy,hf,Prod.mk.eta,frame_eq]
end Platform
end Plateau

end Chambers.Ascend.Dune
