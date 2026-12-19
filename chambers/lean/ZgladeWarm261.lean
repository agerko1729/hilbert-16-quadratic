import ZgladeCove261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune.Glade
open FourCycles Confinement Restoration One.Stable
open Chambers.Affine
open Bautin (model)
open Bautin.Sky (Flight Roof)
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {v:Shelf.Site} {x y r t s:ℝ} {f:Coeff} {m:Plane}

open FourCycles.Focus.General
open Arch.Sap

theorem Pool.foam (h:Pool (codeP p) r) (g:Pole p) (hr:0<r) (hs:0<Ascend.score p):Foam (codeP p) r:=by
  have hh:∀ᶠv in 𝓝 (codeP p),∃m,Pond (param v) m r:=h
  obtain ⟨m,hm⟩:=hh.self_of_nhds
  rw [Shelf.recover] at hm
  rw [g.toSun.upper_eq g.pure (m:=vertex p) g.pos g.rest.zero hm.up hm.zero] at hm
  have he:0<Chambers.Hopf.first (model p) (vertex p):=
    pos_of_mul_pos_right (g.rest.first.trans_gt (mul_pos g.pos hs)) (pow_nonneg g.rest.freq_pos.le 3)
  have hd:0<D4 (mode (field (model p)) (vertex p)):=by unfold Chambers.Hopf.first at he;linarith only [he]
  have:=g.zeroTrace.wpos
  let P:=order g.zeroTrace (F4 _) hd.ne'
  have hP:0<P.c:=mul_pos (by positivity) hd
  obtain ⟨x,hx,hD⟩:=Chambers.Hopf.stable_test P g.zeroTrace (mul_pos hP (show (0:ℝ)<1 by norm_num)) hr
  have hv:=hD.self_of_nhds ((evalu ..).symm.trans g.rest.zero)
  unfold Foam
  rw [Shelf.recover]
  exact ⟨vertex p,x,hm,hx,by simpa [Chambers.Hopf.displacement,model_field] using hv⟩

theorem Foam.rig (g:Foam v r) (ht:v.2.2.2<0) (hs:¬circuit (model (param v))) (hy:Top (param v)):
    Rig 2 true (param v):=by
  obtain ⟨m,x,k,hx,hg⟩:=g
  have hT:(param v).field.trace m<0:=k.toGood.heat (b:=true) k.up k.zero
    (by rw [height_eq k.range,Shelf.height_form];exact ht)
  exact k.rig hT (k.pair hT hx hg).some hs hy

theorem Foam.top (g:Foam v r) (ht:v.2.2.2<0) (hu:Touch 2 true f v):Top (param v):=by
  obtain ⟨m,x,k,hx,hg⟩:=g
  have hT:(param v).field.trace m<0:=k.toGood.heat (b:=true) k.up k.zero
    (by rw [height_eq k.range,Shelf.height_form];exact ht)
  obtain ⟨_,w⟩:=rail k.toGood k.angle hT (k.pair hT hx hg).some.left
  exact Channel.shelter k.toGood (fun _ _=>w.toCold.back) hu

theorem Pool.nurture (h:Pool (codeP p) r) (g:Pole p) (hr:0<r) (hs:0<Ascend.score p)
    (hc:¬circuit (model p)) (hz:Touch 2 true f (codeP p)):Nurture 2 true (codeP p):=by
  have hw:Good (param (codeP p)):=by simpa using g.toGood
  have hu:=hw.top_near (by simpa using Pole.sky g hz) (by simpa using hc)
  have hp:∀ᶠu in 𝓝 (codeP p),¬circuit (model (param u)):=
    (Shelf.works hw.left).eventually (Limit.simple_no_circuit (fun _ hh=>(hw.pure _ hh).ne') hw.toSun.infinity (by simpa using hc))
  filter_upwards [h.keep (h.foam g hr hs),hp,hu] with u hu hs ht hT
  exact hu.rig hT hs ht

end Chambers.Ascend.Dune.Glade
