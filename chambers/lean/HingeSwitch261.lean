import HingeGuide261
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
abbrev gap (f:Coeff) (m:Plane):=D (field f) m
def Rays (f:Coeff) (m:Plane) (a b:ℝ):=∀u∈Icc a b,HasRay (field f) m u
theorem Rays.cont (hh:Rays f m a b) (he:vel f m=0):ContinuousOn (gap f m) (Icc a b):=fun _ hu=>
  (((hh _ hu).regular ((field_eval ..).trans he)).1.sub analyticAt_id).continuousAt.continuousWithinAt
theorem Rays.mono (hh:Rays f m a b) (hl:a≤l) (hu:u≤b):Rays f m l u:=fun _ h=>hh _ ⟨hl.trans h.1,h.2.trans hu⟩
theorem Rays.near (h:Rays f m a b) (he:vel f m=0):∀ᶠq in 𝓝 (f,m),Rays q.1 q.2 a b:=by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  exact fun u hu=>(passes ((field_eval ..).trans he) (h _ hu)).2
theorem cont_gap (he:vel f m=0) (h:HasRay (field f) m a):
    ContinuousAt (fun v:Coeff×Plane=>gap v.1 v.2 a) (f,m):=
  (passes ((field_eval ..).trans he) h).1.continuousAt.comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl
theorem Rays.root (hh:Rays f m a b) (he:vel f m=0) (hl:a<b) (hs:gap f m a*gap f m b<0):
    ∃x∈Ioo a b,x∈hits (field f) m:=
  Rock.Switch.root ⟨hl,hh,hs⟩ ((field_eval ..).trans he)
structure Fall (f:Coeff) (m:Plane) (a b:ℝ):Prop where
  ab:a<b
  ray:Rays f m a b
  l:0<gap f m a
  u:gap f m b<0
structure Wave (f:Coeff) (m:Plane) (a b r:ℝ):Prop where
  fall:Fall f m a b
  br:b<r
  ray:Rays f m b r
  top:0<gap f m r
def Down (f:Coeff) (m:Plane):=∃a b,Fall f m a b
def Pair (f:Coeff) (m:Plane):=∃a b r,Wave f m a b r
theorem Fall.root (h:Fall f m a b) (he:vel f m=0):∃x∈Ioo a b,x∈hits (field f) m:=
  h.ray.root he h.ab (mul_neg_of_pos_of_neg h.l h.u)
theorem Wave.next (h:Wave f m a b r) (he:vel f m=0):∃y∈Ioo b r,y∈hits (field f) m:=
  h.ray.root he h.br (mul_neg_of_neg_of_pos h.fall.u h.top)
theorem Fall.near (h:Fall f m a b) (he:vel f m=0):∀ᶠq in 𝓝 (f,m),Fall q.1 q.2 a b:=by
  filter_upwards [h.ray.near he,(cont_gap he (h.ray a ⟨le_rfl,h.ab.le⟩)).eventually_const_lt h.l,
    (cont_gap he (h.ray b ⟨h.ab.le,le_rfl⟩)).eventually_lt_const h.u] with q hu hl hr
  exact ⟨h.ab,hu,hl,hr⟩
theorem Wave.near (h:Wave f m a b r) (he:vel f m=0):∀ᶠq in 𝓝 (f,m),Wave q.1 q.2 a b r:=by
  filter_upwards [h.fall.near he,h.ray.near he,
    (cont_gap he (h.ray r ⟨h.br.le,le_rfl⟩)).eventually_const_lt h.top] with q hu hl hr
  exact ⟨hu,h.br,hl,hr⟩
theorem Pair.down (h:Pair f m):Down f m:=let ⟨_,_,_,w⟩:=h;⟨_,_,w.fall⟩
theorem Pair.patch (h:Pair f m) (g:Guide f m):Patch f:=by
  obtain ⟨a,b,r,w⟩:=h
  refine ⟨m,g.room.zero,g.hs,?_⟩
  filter_upwards [g.near,w.near g.room.zero] with q h hw he
  obtain ⟨x,hx,hx'⟩:=hw.fall.root he
  obtain ⟨y,hy,hy'⟩:=hw.next he
  exact ((encard_pair (hx.2.trans hy.1).ne).symm.trans_le (encard_mono (pair_subset hx' hy'))).trans (h he).bound

end Chambers.Hinge
