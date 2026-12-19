import AscendDuneBoomAir261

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

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Boom
open Ends (Border)
local notation "bp"=>Ascend.base
variable {L R i:ℝ}

def jet (p:Params):Set Base:={v|v.1=p.A ∧ v.2.1=p.e ∧ Stays 2 false (model p) (fit p v)}

theorem glow (h:Rig 2 false p):∃m x,Red p m x:=by
  obtain ⟨m,z,h⟩:=h
  obtain ⟨x,hx,ht⟩:=h.rises₂
  exact ⟨m,x,hx,(ht x le_rfl hx).le,h.signed⟩
theorem jet_sub (p:Params):jet p ⊆ Ends.Cover p (Shelf.label p):=by
  rintro ⟨a,e,j⟩ ⟨ha,he,hh⟩
  change a=p.A at ha
  change e=p.e at he
  subst a;subst e
  obtain ⟨m,z,h⟩:=hh.1
  exact ⟨h.pos,le_rfl,h.good.away.le,glow ⟨m,z,h⟩⟩
theorem jet_past {v:Base} (h:v∈jet p):∃u∈jet p,v.2.2<u.2.2:=by
  have he:Stays 2 false (model p) (param (map p v)):=by simpa [map] using h.2.2
  let g:=fun t:ℝ=>(v.1,v.2.1,t)
  have hg:Continuous g:=by unfold g;fun_prop
  obtain ⟨j,hj,hq⟩:=(eventually_mem_nhdsWithin.and
    ((hg.continuousAt.eventually ((map_reg p v).continuousAt.eventually he.near)).filter_mono
      (nhdsWithin_le_nhds:𝓝[>] v.2.2≤𝓝 v.2.2))).exists
  exact ⟨g j,⟨h.1,h.2.1,by simpa [map] using hq⟩,hj⟩
theorem jet_max (w:LargerSide p) (hr:Rig 2 false p):
    ∃v∈closure (jet p),v.1=p.A ∧ v.2.1=p.e ∧ p.j<v.2.2 ∧
      (∃b,FullBox (fit p v) b) ∧ Touch 2 false (model p) (codeP (fit p v)) ∧ ¬Rig 2 false (fit p v):=by
  obtain ⟨m,x,h⟩:=glow hr
  obtain ⟨m',z,hh⟩:=hr
  have hq:=h.high w hh.good.away.le
  obtain ⟨_,hb⟩:=h.box w hh.good.away.le
  have hsub:=closure_mono (jet_sub p)
  have hc:=(Ends.compact w hq).of_isClosed_subset isClosed_closure hsub
  have ho:bp p∈jet p:=⟨rfl,rfl,⟨m',z,hh⟩,Access.from_join (.refl hh.live)⟩
  obtain ⟨u,hu,he⟩:=jet_past ho
  obtain ⟨v,hv,hm⟩:=hc.exists_isMaxOn ⟨_,subset_closure hu⟩
    (show ContinuousOn (fun a:Base=>a.2.2) _ by fun_prop)
  obtain ⟨r,hr,ht⟩:=mem_closure_iff_seq_limit.mp hv
  have ha:v.1=p.A:=(isClosed_eq continuous_fst continuous_const).mem_of_tendsto ht
    (Eventually.of_forall (fun n=>(hr n).1))
  have hh:v.2.1=p.e:=(isClosed_eq continuous_snd.fst continuous_const).mem_of_tendsto ht
    (Eventually.of_forall (fun n=>(hr n).2.1))
  have hk:Touch 2 false (model p) (codeP (fit p v)):=(touch_closed 2 false (model p)).mem_of_tendsto
    ((map_reg p v).continuousAt.tendsto.comp ht) (Eventually.of_forall (fun n=>by
      have hu:Stays 2 false (model p) (param (map p (r n))):=by simpa [map] using (hr n).2.2
      exact hu.near.frequently))
  refine ⟨v,hv,ha,hh,he.trans_le (hm (subset_closure hu)),Ends.decode w hq hb (hsub hv),hk,?_⟩
  intro hK
  have hh':Rig 2 false (param (codeP (fit p v))):=by simpa
  obtain ⟨j,hj,he⟩:=jet_past (p:=p) (v:=v) ⟨ha,hh,by simpa using Stays.limit hh' hk⟩
  exact he.not_ge (hm (subset_closure hj))

end Boom
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
