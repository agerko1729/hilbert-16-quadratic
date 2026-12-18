import StrandIdentify261
import StrandLift261

/-! The continued saddle rail and a finite
    shooting segment have the same bottom. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {f:Coeff} {x m y z:Plane}
structure Dip (f:Coeff) (x y:Plane) where
  T:ℝ
  pos:0<T
  g:ℝ→Plane
  left:g 0=x
  right:g T=y
  ode:∀ t∈Icc 0 T,HasDerivAt g (vel f (g t)) t
  down:∀ t∈Ico 0 T,(vel f (g t)).2<0
  turn:(vel f y).2=0

theorem Dip.same (u:Dip f x y) (v:Dip f x z) (h:u.T≤v.T):y=z:=by
  have hh (t) (ht:t∈Icc 0 u.T):HasDerivAt u.g ((field f).eval (u.g t)) t:=by rw [field_eval];exact u.ode _ ht
  have hi (t) (ht:t∈Icc 0 u.T):HasDerivAt v.g ((field f).eval (v.g t)) t:=by
    rw [field_eval];exact v.ode _ ⟨ht.1,ht.2.trans h⟩
  have he:=FourCycles.Field.segment_unique hh hi (u.left.trans v.left.symm) (right_mem_Icc.mpr u.pos.le)
  rw [u.right] at he
  rcases h.eq_or_lt with h|h
  · rwa [h,v.right] at he
  have h:=v.down _ ⟨u.pos.le,h⟩
  rw [←he,u.turn] at h;exact h.false.elim
theorem Dip.unique (u:Dip f x y) (v:Dip f x z):y=z:=by
  rcases le_total u.T v.T with h|h
  · exact u.same v h
  exact (v.same u h).symm
theorem Dip.visit (u:Dip f x y):∃ t>0,Strand.March.go f x t=y:=by
  simpa only [u.left,u.right] using Strand.March.traverses u.pos u.ode

variable {v:Site} {j s b l κ N:ℝ}
def point (v:Site) (b:ℝ):Plane:=((decode v).xNull b,b)
theorem Rail.dip (k:Rail v m j b) (ht:s<0):Nonempty (Dip (j • F v) (k.z s) (point v b)):=by
  let z(t:ℝ):=k.z (t+s)
  have h₀:z 0=k.z s:=by simp [z]
  have he:z (-s)=point v b:=by simp [z,k.start,point]
  refine ⟨⟨-s,neg_pos.mpr ht,z,h₀,he,?_,?_,by rw [show point v b=k.z 0 from k.start.symm];exact k.still⟩⟩
  · intro t ht
    have hh:=(k.ode (t+s) (by linarith only [ht.2])).scomp t ((hasDerivAt_id' t).add_const s)
    rw [one_smul] at hh;exact hh
  exact fun t ht=>k.down _ (by linarith only [ht.2])
theorem Rail.meets {u:Strand.Site} {T:Strand.Thread u} (c:T.Chart)
    (k:Rail v m j b) (he:c.rib ((j • F v,m),m.2)=m.1)
    (ht:c.scale ((j • F v,m),m)<0) (ha:∀ y∈Icc l m.2,c.Across ((j • F v,m),y))
    (hl:b<l) (hr:l<m.2):∃ t<0,k.z t=(c.rib ((j • F v,m),l),l):=by
  obtain ⟨t,ht',hy⟩:=k.crosses le_rfl (k.initial.trans_lt hl) hr
  have hh (s:ℝ) (hs:s≤t):k.y s∈Icc l m.2:=
    ⟨hy.symm.trans_le (k.anti.antitoneOn (hs.trans ht'.le) ht'.le hs),(k.distance (hs.trans ht'.le)).le⟩
  have hp:=c.identifies (v:=(j • F v,m)) (s:=t) (z:=k.z) he ht (ha _ (right_mem_Icc.mpr hr.le))
    (fun s hs=>ha _ (hh s hs)) (fun s hs=>k.ode _ (hs.trans ht'.le)) k.limit
  change (k.z t).2=l at hy
  rw [hy] at hp;exact ⟨t,ht',Prod.ext hp hy⟩

variable {u:Strand.Site} {B:Fan u}
theorem Rail.base (k:Rail v m 1 b) (h:B.Band κ N (F v,m) l) (hl:b<l):
    ∃ t<0,k.z t=B.base l ((F v,m),0):=by
  obtain ⟨t,ht,he⟩:=k.meets B.r (by rw [one_smul];exact h.center.1) (by rw [one_smul];exact h.left_rate)
    (fun y hy=>by rw [one_smul];exact (h.all _ hy).forward) hl h.high
  exact ⟨t,ht,by simpa only [one_smul,Fan.base,Fan.left,add_zero] using he⟩
theorem Rail.apex (k:Rail v m (-1) b) (h:B.Band κ N (F v,m) l) (hl:b<l):
    ∃ t<0,k.z t=B.apex l ((F v,m),0):=by
  obtain ⟨t,ht,he⟩:=k.meets B.l (by rw [neg_one_smul];exact h.center.2) (by rw [neg_one_smul];exact h.right_rate)
    (fun y hy=>by rw [neg_one_smul];exact (h.all _ hy).backward) hl h.high
  exact ⟨t,ht,by simpa only [neg_one_smul,Fan.apex,Fan.right,Strand.flip,sub_zero] using he⟩
end Chambers.Sct.Jump.Wire