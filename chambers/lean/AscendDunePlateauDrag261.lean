import AscendDunePlateauSail261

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
open Arch.Knit (Key)
local notation "home"=> (loc (point p a) 0,a)
namespace Platform
variable (j:Platform (point p a))

open Braid (bud Pin)
open Stream.Rill (pt)
def shift (b:ℝ) (w:Row):Row:=(j.sail (key w,b),w.2)
include j in
theorem goes (h:Head p) (ha:a∈Ico p.A (idx p)) (hJ:bud f (point p a) 0):
    ∃b∈Ioo a (idx p),bud f (point p b) 0:=by
  obtain ⟨r,hr,hR⟩:=Metric.eventually_nhds_iff.mp (j.enables h ha)
  obtain ⟨b,hb,hS⟩:=((show ∀ᶠb in 𝓝[>] a,b∈Ioo a (min (idx p) (a+r)) from Ioo_mem_nhdsGT
    (lt_min ha.2 (lt_add_of_pos_right _ hr))).and ((j.trace_eq h ha).filter_mono nhdsWithin_le_nhds)).exists
  have hk {v:Key} (hv:dist v (loc (point p a) 0)<r) {s:ℝ} (hs:s∈Icc a b):
      dist (v,s) home<r:=by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact ⟨hv,by linarith only [hs.2,hb.2.trans_le (min_le_right ..)]⟩
  let w:=pt (point p a) 0
  have hw:key w=loc (point p a) 0:=rfl
  have hc:ContinuousAt (j.shift b) w:=by
    have hs:ContinuousAt j.sail (key w,b):=(hR (hk (by rw [hw,dist_self];exact hr) ⟨hb.1.le,le_rfl⟩)).1
    exact (hs.comp (f:=fun v=>(key v,b)) (key_cont.continuousAt.prodMk continuousAt_const)).prodMk continuousAt_snd
  change j.sail (loc (point p a) 0,b)=site p b at hS
  have hf:j.shift b w=pt (point p b) 0:=by rw [shift,hw,hS,←site_record];rfl
  have hs:Tendsto (j.shift b) (𝓝 w) (𝓝 (pt (point p b) 0)):=by rw [←hf];exact hc
  refine ⟨b,⟨hb.1,hb.2.trans_le (min_le_left ..)⟩,mem_closure_iff_frequently.mpr (hs.frequently ?_)⟩
  have hx:∀ᶠv in 𝓝 w,dist (key v) (loc (point p a) 0)<r:=
    key_cont.continuousAt.eventually_mem (Metric.ball_mem_nhds _ hr)
  refine ((mem_closure_iff_frequently.mp hJ).and_eventually (hx.and j.fit)).mono ?_
  rintro v ⟨⟨m,hJ⟩,hv,hF⟩
  have he:j.tide (key v) a=param v.1:=by
    rw [tide,sail,Function.comp_apply,step_zero,hF (.inr ⟨m,hJ.edge,hJ.flat⟩)]
  have h₀:∃m,Pin f (j.tide (key v) a) m v.2:=by rw [he];exact ⟨_,hJ⟩
  have ht:∀t∈Icc a b,Carries (j.tide (key v)) v.2 t:=fun _ ht=>(hR (hk hv ht)).2 hJ.edge.ray.pos
  exact carry h₀ ht b ⟨hb.1.le,le_rfl⟩
end Platform
end Plateau

end Chambers.Ascend.Dune
