import RichFill261
open Set
noncomputable section
namespace Chambers.Sct.Rich.Vessel
open Chambers.Affine Wheel Flank
variable {v:Well} (u:Vessel v) (h:v.Prime)
include h
theorem breadth : act u.A (1,-u.r)=(u.k*u.x*v.g,u.k*u.x) := by
  have hx:=congrArg (fun M=>act M (u.r,1)) (u.frame.derivative 0)
  rw [act_zero,zero_add,act_comp,act_comp,u.line h] at hx
  have ha: act (jac u.P.W 0) (u.r,1)= -(1,-u.r):=by
    simp [Base.W,SecWeak.S,act,jac]
  rw [ha,act_neg] at hx
  have hb:act (jac u.f v.M) (u.x,0)= -(u.k*u.x*v.g,u.k*u.x):=by
    unfold f
    rw [Well.F,v.terms h.unit]
    ext <;>simp [act,jac,Offset.Raw.make,Well.M,Well.pole,Well.seed,Well.A] <;>ring
  exact neg_inj.mp (hx.symm.trans hb)
theorem richness : 0<pressure u.P u.r:=by
  have ht: v.A+v.seed<0:=by
    unfold Well.seed
    linarith only [h.scaled,mul_pos h.positive h.polar]
  have hx:pressure u.P u.r=u.k^2*u.x*(v.A+v.seed):=by
    have he:=(u.frame.eigenvalues (1,-u.r)).1
    rw [u.breadth h,smul_tr,Node.neg_tr,trace,Well.F,v.terms h.unit] at he
    rw [pressure_eq]
    simp [tr,Offset.Raw.make,Well.M,Well.pole,Well.seed,Well.A] at he ⊢
    linear_combination he
  rw [hx]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sq_pos_of_pos u.clock) (u.offset h)) ht
theorem box : Box u.P u.r :=
  ⟨(u.positive h).1,(u.positive h).2,u.merit h,u.root h,u.gap h,u.width h,(u.boundary h).1,
    (u.boundary h).2,u.richness h,u.other h,u.two h⟩
theorem free (hp:v.link.Pure) : Cut.FreeWall u.P := by
  have ht:=u.box h
  have he:=u.link h
  have hc:=hp.2.2.2.2
  refine ⟨⟨(seen _).zero,(seen _).det,(SecWeak.origin ..).2.1,ht.outer.simple,ht.outer.angle.1,?_,?_,?_⟩,ht.merit⟩
  · exact fun hh=>hc.nocircuit (he.inverse.orbital.carry_circuit (scale_circuit (inv_pos.mpr u.clock) hh))
  · intro z T hz
    have hv:=he.conjugacy.symm.periodic ((clockChange _ _ (inv_ne_zero u.clock.ne')).periodic hz.projects)
    obtain ⟨y,t,hy,_⟩:=Lift.of_periodic hv
    exact hc.no_orbit _ _ hy
  intro q hz hd htr
  by_contra hn
  exact (ht.last hz hd hn).ne htr
end Chambers.Sct.Rich.Vessel
namespace Chambers.Twin.Branch.Mixed
open Chambers.Affine Wheel Flank
theorem dock {v:Well} (h:v.Prime) (hp:v.link.Pure) : JoinedIn Pair.mixed v.boat stop :=by
  obtain ⟨u⟩:=Sct.Rich.build h
  have hm:=u.mark h
  have hg:=(u.box h).home (u.free h hp) hm.1 hm.2.1 hm.2.2
  have ht:TraceWall.Wall u.P.W 0 u.target 1 (-1):=hg.source_mem
  have hk:=ht.dial (inv_pos.mpr u.clock)
  have hz:TraceWall.Wall (v.link.form (-v.link.β)) (1,0) (-1,0) 1 (-1):=hp.inside
  have hv:=hz.path (u.link h) (u.direct h)
  rw [u.base h] at hv
  exact hv.trans (hk.symm.trans hg)
theorem pure_join {a:Pair} (h:a.Pure) : JoinedIn Pair.mixed (a.ride 1 (-a.β)) stop:=by
  rcases reduce h with h|⟨v,hv,hk,he⟩
  · exact h
  exact he.trans (dock hv hk)
end Chambers.Twin.Branch.Mixed