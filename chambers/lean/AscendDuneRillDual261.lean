import AscendDuneRillCap261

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

open Fence.Port (Pair)
theorem hard (h:Tests.Clean p.field m):Hard p m:=by
  intro x hx hf
  obtain ⟨G,hG,hr⟩:=hx.ray.orbit hx.zero hx.fix
  have he:launch m x∈G∩markRay m:=hG.symm ▸ mem_singleton _
  have hs:=hx.periodic.eq_of_mem hr.periodic hx.launch_mem he.1
  rw [Duets.D,delta_eq hx.ray hx.zero] at hf
  exact h _ (hs ▸ hx.surrounds) _ _ hr (sub_eq_zero.mp hf)
theorem dual (h:Good p) (hp:0<p.θ) (hx:Cross p m x) (hy:Cross p m y)
    (he:x≠y) (ht:0<p.field.trace m):Hard p m∧(p.field.nest m).encard=2:=by
  have hS:=stable h hp hx.zero hx.pos ht
  have hle:(p.field.nest m).encard≤2:=(ENat.lt_add_one_iff (by simp : (2:ℕ∞) ≠ ⊤)).mp (lt_of_not_ge hS.2)
  have h₀:({x,y}:Set ℝ)⊆hits p.field m:=pair_subset ⟨hx.ray,sub_eq_zero.mpr hx.fix⟩ ⟨hy.ray,sub_eq_zero.mpr hy.fix⟩
  have hv:2≤(p.field.nest m).encard:=by
    rw [←encard_pair he]
    exact (encard_mono h₀).trans (hit_count (enclosed_good hx.surrounds hx.zero) (horiz p) ht.ne')
  refine ⟨hard (hS.1 ?_),le_antisymm hle hv⟩
  intro G _ _ huniq
  have hsub:p.field.nest m⊆{G}:=fun _ he=>mem_singleton_iff.mpr (huniq _ he.1.1 he.2.2).symm
  have hg:=hv.trans (encard_mono hsub)
  simp at hg
theorem Pin.only (h:Pin f p m x) (hy:Cross p m y):y=x:=by
  by_contra hn;exact (dual h.good h.angle hy h.edge hn h.hot).1 h.edge h.flat
structure SignTest (p:Params) (m:Plane):Prop extends Good p where
  angle:0<p.θ
  hot:0<p.field.trace m
  pair:∃x y,Ascend.Dip p m x y
theorem SignTest.gain (h:SignTest p m):Hard p m∧(p.field.nest m).encard=2∧Climbs p m:=by
  obtain ⟨l,r,hd⟩:=h.pair
  have s:Pocket p m l r:=⟨hd.he,hd.hy,h.hot,hd.lt,hd.ret,hd.neg,hd.pos⟩
  obtain ⟨a,b,hab,_,_,ha,hb⟩:=s.roots
  obtain ⟨hH,h₂⟩:=dual h.toGood h.angle ha hb hab.ne h.hot
  let P:Fence.Port.Pair p m:=⟨a,b,ha,hb,hab⟩
  have hclass {t}(ht:Cross p m t):t=a∨t=b:=by
    have hg:t∈hits p.field m:=⟨ht.ray,sub_eq_zero.mpr ht.fix⟩
    rwa [Duets.exhaust P h.hot.ne' h₂.le,mem_insert_iff,mem_singleton_iff] at hg
  obtain ⟨c,hc,hh⟩:=Duets.source_falling ha h.hot
  have hfall:=hh.lt_of_ne (hH hc)
  obtain ⟨u,_,hu,hv⟩:=hd.repeller
  have hu' := hv.lt_of_ne (hH hu).symm
  have h₁:c≤a:=by
    obtain ⟨L,R,hL,hl,hr,hleft,_,hret⟩:=Ascend.window ha h.hot ha.ray.pos le_rfl
    have hV (t : ℝ) (hh : t∈Icc L a) := hret t ⟨hL.trans_le hh.1,hh.2.trans hr.le⟩
    obtain ⟨t,ht,he,hD⟩ := find_cross false (f:=Δ p m) hl
      (fun t ht=>((hV t ht).regular ha.zero).1.sub analyticAt_id)
      ⟨hleft.le,(sub_eq_zero.mpr ha.fix).le⟩
    have h₀:Cross p m t:=⟨ha.zero,ha.pos,hV _ ht,sub_eq_zero.mp he⟩
    rw [(hclass h₀).resolve_right (ht.2.trans_lt hab).ne] at hD
    have hU:0<deriv (Δ p m) u:=hu'
    have he:u=b:=(hclass hu).resolve_left (fun h=>hU.not_ge (h.symm ▸ hD))
    exact ((hclass hc).resolve_right (fun e=>hfall.not_ge ((he.trans e.symm) ▸ hU.le))).le
  have hl:deriv (Δ p m) a<0:=((hclass hc).resolve_right (h₁.trans_lt hab).ne) ▸ hfall
  have he:u=b:=(hclass hu).resolve_left (fun e=>hl.not_ge (e ▸ hv))
  refine ⟨hH,h₂,b,hb,fun t ht hT=>?_⟩
  rw [(hclass hT).resolve_left (hab.trans_le ht).ne',←he]
  exact hu'

end Stream.Rill
end Chambers.Ascend.Dune
