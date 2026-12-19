import ZephyrWaveAhead261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
namespace Ridge
open Arch.Arc.Loom (Road Fold)
open Braid (Facet)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (Stream.Rill.read p,(0:ℝ))

open Dune.Course (Track)
variable {b:Dike.Grid c}
include r in
theorem outrun (he:p=Stream.Rill.body c u) (h:Facet p m x) (hf:Approach f b e u x) (hB:Buffer c b.T e):
    ∃v,Ahead b e u v ∧∃m x,Stone f (Stream.Rill.body c v) m x:=by
  obtain ⟨hS,w⟩:=rules h.toSun h.small h.edge h.cold h.flat.le
  have hq:p.q=c.q:=by rw [he];rfl
  have hC:p.C=c.C:=by rw [he];rfl
  have hr:Stream.Rill.read p=u:=by rw [he,read_body (he ▸ w.toSun)]
  obtain ⟨s,hs,hK,hW⟩:=select a b w hS hq hC h.edge h.flat (he.symm ▸ hf.valid (he ▸ w))
    (he.symm ▸ hf.soft (he ▸ w.toSun)) (hB.move (Dike.angle hq hC))
  let d:=go a x s
  have hj:col a.thread.val (0,speedF p d) (loc p x)=0:=
    (impulse a h.toSun h.edge d).symm.trans (zero_pay a w.toSun h.edge h.flat s)
  have hv:=Stream.Rill.Sill.next_D r d (Stream.Rill.Sill.next_reg r d h).differentiableAt
  rw [Stream.Rill.Sill.speed_eq r d h hj,hr] at hv
  have hx:ContDiffAt ℝ 1 (Stream.Rill.Sill.next r d) (u,0):=by rw [←hr];exact (Stream.Rill.Sill.next_reg r d h).contDiffAt
  have hn:Stream.Rill.Sill.next r d (u,0)=u:=by rw [←hr,Stream.Rill.Sill.next₀ r d h]
  have hA:=ahead (he ▸ w) hf hB.step.le (show Cuts b (Stream.Rill.body c u) d by rwa [←he])
    (show Raises (Stream.Rill.body c u) b.T e d by rwa [←he]) (go_pos a w s) hx hn hv
  have hE:=ready r d h (inside w a hs) hj
  rw [hr] at hE
  obtain ⟨T,hT,hR⟩:=prod_radius hE
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 T from Ioo_mem_nhdsGT hT).and hA).exists
  have h₀:Ready r d (u,t):=hR.self_of_nhds t (by rw [abs_of_pos ht.1];exact ht.2)
  have hU:ContinuousAt (fun v=>Stream.Rill.Sill.next r d (v,t)) u:=h₀.1.continuousAt.comp (f:=fun v:Base=>(v,t)) (by fun_prop)
  have hF:=h₀.facet
  have ha:Peak (Stream.Rill.body c (Stream.Rill.Sill.next r d (u,t))):=by
    have he':∀v,Stream.Rill.body p v=Stream.Rill.body c v:=by rw [he];intro v;rfl
    rw [←he']; exact (rules hF.toSun hF.small hF.edge hF.cold hF.flat.le).2
  have hZ:=hR.and (hU.eventually (hh.near ha))
  have hL:Tendsto (fun z:Base×ℝ=>(Stream.Rill.frame p z.1,z.2)) (𝓝 (u,x)) (𝓝 (pt p x)):=by
    rw [pt,←frame_read h.toSun,hr]
    exact (((frame_reg p).continuous.comp continuous_fst).prodMk continuous_snd).tendsto (u,x)
  obtain ⟨z,⟨m,hm,_⟩,hM,hs,ha⟩:=(hf.and_eventually ((hL.eventually (startP (f:=f) r d h)).and (continuousAt_fst.eventually hZ))).exists
  have he':∀v,Stream.Rill.body p v=Stream.Rill.body c v:=by rw [he];intro v;rfl
  rw [←he'] at hm
  have hk:=ride r d (hM z.1 m rfl hm) (T:=t) (fun y hy=>hs y (by rw [abs_of_nonneg hy.1];exact hy.2.trans_lt ht.2)) t ⟨ht.1.le,le_rfl⟩
  unfold Stream.Rill.Sill.game at hk
  rw [he'] at hk
  exact ⟨_,ha,_,_,hk⟩
end Ridge

end Tidepool

end Zephyr
end Chambers.Ascend.Dune
