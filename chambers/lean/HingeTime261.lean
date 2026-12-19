import HingeAxis261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
theorem ray_image (e:Plane→Plane) (he:∀x:ℝ,e (launch 0 x)=launch 0 x):e '' markRay 0=markRay 0:=by
  apply Set.Subset.antisymm
  · rintro _ ⟨w,⟨t,ht,rfl⟩,rfl⟩;exact ⟨_,ht,(he t).symm⟩
  rintro _ ⟨t,ht,rfl⟩;exact ⟨_,⟨t,ht,rfl⟩,he t⟩
theorem reverse_hit (h:(field f).FirstHit (markRay 0) (launch 0 x) (launch 0 y)):
    (field (back f)).FirstHit (markRay 0) (launch 0 y) (launch 0 x):=by
  let e:=clockChange f (-1) (by norm_num)
  have he (x:ℝ):e.map (launch 0 x)=launch 0 x:=rfl
  have ha:=e.firstHit_reverse (by change (-1:ℝ)<0;norm_num) h
  rw [ray_image _ he,he,he] at ha
  let k:=(mirror_push ((-1:ℝ) • f)).conjugacy
  have hk (x:ℝ):k.map (launch 0 x)=launch 0 x:=by
    change act mirror2 (launch 0 x)+0=_
    rw [add_zero,mirror2_apply,flip_launch]
  have hb:=k.firstHit (by change (0:ℝ)<1;norm_num) ha
  rw [ray_image _ hk,hk,hk] at hb
  exact hb
abbrev ret (f:Coeff):=rayReturn (field f) 0
theorem back_hit (h:HasRay (field f) 0 x):ret (back f) (ret f x)=x:=
  rayReturn_eq h.pos (reverse_hit h.hit)
theorem back_ray (ha:Axis f) (h:HasRay (field f) 0 x):HasRay (field (back f)) 0 (ret f x):=by
  have he:=back_hit h
  unfold ret at he ⊢
  exact ⟨h.pos',he.symm ▸ h.pos,(ha.mirror.line _ h.pos').ne',
    by rw [he];exact (ha.mirror.line _ h.pos).ne',by rw [he];exact reverse_hit h.hit⟩
theorem back_period (hg:(field f).PeriodicOrbit G) (hs:Surrounds G 0):
    (field (back f)).PeriodicOrbit (flipY '' G) ∧ Surrounds (flipY '' G) 0:=by
  let k:=(mirror_push ((-1:ℝ) • f)).conjugacy
  have hk:(k.map:Plane→Plane)=flipY:=funext fun z=>(add_zero _).trans (mirror2_apply z)
  have he: (field ((-1:ℝ) • f)).PeriodicOrbit G:=by
    have he:=(clockChange f (-1) (by norm_num)).periodic hg
    change (field _).PeriodicOrbit (id '' G) at he
    rwa [image_id] at he
  have hu:=k.periodic he
  have hv:=FourCycles.Conjugacy.surrounds_map k.map hs
  rw [hk] at hu hv
  rw [flip_zero] at hv
  exact ⟨hu,hv⟩

end Chambers.Hinge
