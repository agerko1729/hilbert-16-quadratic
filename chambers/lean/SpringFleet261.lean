import SpringLand261
import SpringStrong261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
structure Red (p:Raw) (m:Plane) (x:ℝ) (G:Set Plane):Prop where
  hit:x∈hits (field p.make) m
  up:0≤deriv (Confinement.delta (field p.make) m) x
  orbit:(field p.make).PeriodicOrbit G
  peg:launch m x∈G
theorem Double.red (c:Double p m):∃x G,Red p m x G:=by
  have hm:=c.view.2.2
  obtain ⟨x,hx,hh⟩:=changes hm (horizontal p) ((field_trace ..).trans_ne c.1.trace)
    (congrArg Prod.snd c.1.full) true
  obtain ⟨G,hG,hr⟩:=hx.1.orbit hm.1 (sub_eq_zero.mp hx.2)
  exact ⟨x,G,hx,hh,hr.periodic,(hG.symm.subset (mem_singleton _)).1⟩
theorem Red.stay {K:Set Space} (h:Red p m x G) (c:Double p m) (hh:Lift.up '' G⊆K):
    Limit.AffineLocal.Stays (-p.make) K (launch m x):=by
  have hm:=c.view.2.2
  have hd:=h.up
  rw [delta_eq h.hit.1 hm.1,sub_nonneg] at hd
  obtain ⟨I,hi,hr⟩:=h.hit.1.orbit hm.1 (sub_eq_zero.mp h.hit.2)
  have he:=hr.periodic.eq_of_mem h.orbit (hi.symm.subset (mem_singleton _)).1 h.peg
  subst I
  obtain ⟨w,T,hw,hK⟩:=Lift.of_periodic h.orbit
  obtain ⟨t,ht⟩:=hK.symm.subset (mem_image_of_mem Lift.up h.peg)
  apply Sct.Inlet.reverse_bound (hw.shift t) (by simpa using ht) (fun s=>hh (hK.subset (mem_range_self (s+t))))
  have heq:range (affine ∘ fun s=>w (s+t))=G:=by
    rw [←Wheel.lift_eq hK]
    ext p
    constructor
    · rintro ⟨s,rfl⟩;exact mem_range_self (s+t)
    rintro ⟨s,rfl⟩;exact ⟨s-t,by simp⟩
  rw [←Chambers.Return.multiplier (hw.shift t) (heq.symm ▸ hr)]
  exact hd
structure Fleet (f:Coeff) (p:Raw) (m:Plane) where
  v:ℕ→Raw
  n:ℕ→Plane
  fields:Tendsto (fun i=>(v i).make) tail (𝓝 p.make)
  marks:Tendsto n tail (𝓝 m)
  haul:∀i,carries f (v i) (n i)
  x:ℕ→ℝ
  g:ℕ→Set Plane
  red:∀i,Red (v i) (n i) (x i) (g i)
def Fleet.Slide (w:Fleet f p m) (N:ℝ):=∃a:ℕ→ℝ,Tendsto a tail (𝓝 0) ∧ ∀i,w.v i=slide p N (a i)
theorem Land.fleet (h:Land f p M N m):∃w:Fleet f p m,w.Slide N:=by
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_frequently.mpr h.here)
  have hu:=ht.fst_nhds.mono_left tail_le
  have hh:∀i,carries f (slide p N (v i).1) (v i).2:=hv
  choose x G hx using fun i=>(hh i).1.red
  exact ⟨⟨_,_,(toField p N).comp hu,ht.snd_nhds.mono_left tail_le,hh,x,G,hx⟩,_,hu,fun _=>rfl⟩
end Chambers.Rock.Spring