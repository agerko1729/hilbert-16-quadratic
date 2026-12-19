import AscendDuneSillRide261
import AscendDuneSillGain261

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

open Braid (Facet)
open Arch.Knit (key put)
open Motion (col)
open Joint (loc)
variable {a:Scene p m} {k:Fold a x}
variable (r:Road k.value (codeP p)) (d:Base)
local notation "home" => (read p,(0:ℝ))

def Ahead (p:Params) (i:Plane) (B:ℝ) (u:Base):=Deep p i u∧u.1<p.A∧u.2.1<B
theorem Ahead.near (h:Ahead p i B u):∀ᶠv in 𝓝 u,Ahead p i B v:=
  h.1.near.and ((continuousAt_fst.eventually_mem (Iio_mem_nhds h.2.1)).and
    (continuousAt_snd.fst.eventually_mem (Iio_mem_nhds h.2.2)))
theorem gains (h:Facet p m x) (hg:Gate p i) (hB:total p≤B) (hs:Cue p i B d)
    (hj:col a.thread.val (0,speedF p d) (loc p x)=0):
    ∀ᶠt in 𝓝[>] (0:ℝ),Ahead p i B (next r d (read p,t)):=by
  have ht:=next_D r d (next_reg r d h).differentiableAt
  rw [speed_eq r d h hj] at ht
  have he:∀ᶠt in 𝓝[>] (0:ℝ),total p+t*d.2.1<B:=by
    rcases hs.slow with hh|hh
    · filter_upwards [eventually_mem_nhdsWithin] with t ht
      linarith only [hB,mul_neg_of_pos_of_neg (show 0<t from ht) hh]
    have hv:ContinuousAt (fun t:ℝ=>total p+t*d.2.1) 0:=by fun_prop
    exact (hv.eventually_mem (Iio_mem_nhds (by simpa))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs.shield.follows h.toSun hg (next₀ r d h) ht,he,eventually_mem_nhdsWithin] with t hk he ht
  exact ⟨hk,add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hs.fast),he⟩
include r in
theorem outrun (h:Facet p m x) (hg:Gate p i) (hB:total p≤B) (hs:Cue p i B d)
    (hj:col a.thread.val (0,speedF p d) (loc p x)=0)
    (hf:∃ᶠz in 𝓝 (pt p x),∃u m,z.1=frame p u∧ Braid.Pin f (body p u) m z.2):
    ∃v,Ahead p i B v ∧ ∃m x,Braid.Pin f (body p v) m x:=by
  obtain ⟨T,hT,hR⟩:=prod_radius (ready r d h hs hj)
  obtain ⟨t,ht,he⟩:=((show ∀ᶠt in 𝓝[>] (0:ℝ),t∈Ioo 0 T from Ioo_mem_nhdsGT hT).and (gains r d h hg hB hs hj)).exists
  have h₀:Ready r d (read p,t):=hR.self_of_nhds t (by rw [abs_of_pos ht.1];exact ht.2)
  have hU:ContinuousAt (fun v=>next r d (v,t)) (read p):=h₀.1.continuousAt.comp (f:=fun v:Base=>(v,t)) (by fun_prop)
  have hW:=hR.and (hU.eventually he.near)
  obtain ⟨z,⟨u,m,hu,hj⟩,hv,⟨hs,he⟩⟩:=(hf.and_eventually ((startP r d h).and ((trim_lim h.toSun).eventually hW))).exists
  simp only [hu,trim_frame] at hs he
  have hk:=ride r d (hv _ _ hu hj) (T:=t) (fun y hy=>hs y (by rw [abs_of_nonneg hy.1];exact hy.2.trans_lt ht.2)) t ⟨ht.1.le,le_rfl⟩
  exact ⟨_,he,_,_,hk⟩

theorem forbid (h:Root f c i B u) (he:p=body c u) (hh:Facet p m x)
    (hf:∃ᶠz in 𝓝 (pt p x),∃v∈seed f c i B,∃m,z.1=frame c v∧Braid.Pin f (body c v) m z.2):False:=by
  have hg:Gate p i:=he.symm ▸ h.gate
  have hB:total p≤B:=by rw [he,b_val h.sunny];exact h.bound.2.1.2
  have hf:∃ᶠz in 𝓝 (pt p x),∃v m,z.1=frame p v∧Braid.Pin f (body p v) m z.2:=by
    rw [he] at hf ⊢
    exact hf.mono fun _ ⟨v,_,m,hu,hj⟩=>⟨v,m,hu,hj⟩
  obtain ⟨a⟩:=scene hh.toSun hh.edge.pos hh.edge.zero (good_det (enclosed_good hh.edge.surrounds hh.edge.zero))
  obtain ⟨k⟩:=Braid.fold hh a
  obtain ⟨r⟩:=road (Braid.regular k hh) (Braid.passes k hh).ne'
  obtain ⟨d,hs,hj⟩:=plan hh a (he.symm ▸ h.data) hg h.pos
  obtain ⟨v,⟨ha,hV,hh⟩,m,x,j⟩:=outrun r d hh hg hB hs hj hf
  have hA:Gate (body p v) i:=ha.gate j.toSun
  rw [he,bind] at hA j
  rw [he] at hV
  change v.1<u.1 at hV
  exact hV.not_ge (h.min v ⟨⟨j.small.large.le,hV.le.trans h.bound.1.2⟩,hh.le,hA,m,x,j⟩)

end Sill
end Stream.Rill
end Chambers.Ascend.Dune
