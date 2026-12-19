import AscendDuneSillShield261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

namespace Sill
open Basin (Area)
variable {i:Plane} {B:ℝ} {u d:Base}

def seed (f:Coeff) (p:Params) (i:Plane) (B:ℝ):Set Base:=
  {u|u.1∈Icc 2 p.A∧u.2.1≤B∧Gate (body p u) i ∧∃m x,Braid.Pin f (body p u) m x}
def box (p:Params) (B:ℝ):Set Base:=Icc 2 p.A ×ˢ (Icc 0 B ×ˢ Icc (-(1+p.A)*B) 0)
theorem box_compact (p:Params) (B:ℝ):IsCompact (box p B):=isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
theorem inside:closure (seed f c i B)⊆box c B:=by
  apply closure_minimal _ (box_compact c B).isClosed
  rintro u ⟨hu,hb,_,m,x,h⟩
  let p:=body c u
  have ha:0≤p.α:=h.small.alpha
  have he:p.α≤total p:=le_add_of_nonneg_right h.away.le
  rw [←b_val h.toSun] at hb
  have hp:0≤1+p.A:=(add_pos zero_lt_one h.pos).le
  have hL:1+p.A≤1+c.A:=by change 1+u.1≤1+c.A;linarith only [hu.2]
  have hw:p.α*(1+p.A)≤B*(1+c.A):=mul_le_mul (he.trans hb) hL hp (ha.trans (he.trans hb))
  have h₀:u.2.2= -p.α*(1+p.A):=(h_val h.toSun).symm.trans (start h.toSun)
  change u.1∈Icc 2 c.A∧u.2.1∈Icc 0 B∧u.2.2∈Icc (-(1+c.A)*B) 0
  rw [←b_val h.toSun,h₀]
  exact ⟨hu,⟨ha.trans he,hb⟩,by linarith only [hw],mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hp⟩
structure Root (f:Coeff) (c:Params) (i:Plane) (B:ℝ) (u:Base):Prop where
  sun:Sun c
  pos:0<B
  span:∀v:Base,v.1∈Icc 2 c.A→Data (body c v) i B
  here:u∈closure (seed f c i B)
  min:∀v∈seed f c i B,u.1≤v.1
theorem root (j:Braid.Pin f p m x):∃i B u,Root f p i B u:=by
  obtain ⟨i,B,h,hB,he,ht⟩:=choose j.toGood j.small
  have hb:read p∈seed f p i B:=by
    refine ⟨⟨j.small.large.le,le_rfl⟩,he.le,?_⟩
    rw [body_read j.toSun];exact ⟨h,_,_,j⟩
  have hc:IsCompact (closure (seed f p i B)):=(box_compact _ _).of_isClosed_subset isClosed_closure inside
  obtain ⟨u,hu,hm⟩:=hc.exists_isMinOn ⟨_,subset_closure hb⟩ continuous_fst.continuousOn
  exact ⟨_,_,_,j.toSun,hB,ht,hu,fun _ hv=>hm (subset_closure hv)⟩
namespace Root
variable (h:Root f c i B u)
include h
theorem bound:u∈box c B:=inside h.here
theorem data:Data (body c u) i B:=h.span _ h.bound.1
theorem sunny:Sun (body c u):=Rill.sun h.sun (by linarith only [h.bound.1.1])
theorem gate:Gate (body c u) i:=by
  obtain ⟨v,hv,hl⟩:=mem_closure_iff_seq_limit.mp h.here
  intro y hy
  rw [←form_poly h.sunny]
  apply ge_of_tendsto ((poly_smooth c i).continuous.continuousAt.tendsto.comp (hl.prodMk_nhds tendsto_const_nhds))
  refine Eventually.of_forall fun n=>?_ 
  change 0≤poly c i (v n,y)
  obtain ⟨m,x,j⟩:=(hv n).2.2.2
  rw [form_poly j.toSun]
  exact (hv n).2.2.1 y hy
theorem area:Area (body c u):=by
  obtain ⟨v,hv,hl⟩:=mem_closure_iff_seq_limit.mp h.here
  exact Braid.survives hl (fun n=>(hv n).2.2.2.choose_spec.choose_spec.small)
theorem good:Good (body c u):=Braid.good h.sunny h.area (h.gate.exit h.sunny h.data.pos)
theorem hit:∃m x,Bay (body c u) m∧ Braid.bud f (body c u) x∧
    (∃ᶠz in 𝓝 (pt (body c u) x),∃v∈seed f c i B,∃m,z.1=frame c v∧ Braid.Pin f (body c v) m z.2) ∧
    ((x=0∧(body c u).field.trace m=0)∨Cross (body c u) m x):=by
  obtain ⟨v,hv,hl⟩:=mem_closure_iff_seq_limit.mp h.here
  choose m x j using fun n=>(hv n).2.2.2
  have ht:Tendsto (fun n=>codeP (body c (v n))) atTop (𝓝 (codeP (body c u))):=by
    simpa only [record,Function.comp_def] using (frame_reg c).continuous.continuousAt.tendsto.comp hl
  obtain ⟨z,y,hz,hy,hY⟩:=Braid.tight h.sunny h.area (fun n=>(j n).toSun) (fun n=>(j n).small) ht
    (fun n=>(j n).edge) (fun n=>(j n).flat.le)
  refine ⟨z,y,hz,closure_mono (range_subset_iff.mpr fun n=>Braid.grow (j n)) hy,?_,hY⟩
  apply (mem_closure_iff_frequently.mp hy).mono
  rintro _ ⟨n,rfl⟩;exact ⟨v n,hv n,m n,record ..,j n⟩
end Root

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
