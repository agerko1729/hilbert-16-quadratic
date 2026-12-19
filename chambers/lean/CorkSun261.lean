import CorkDeck261
import LagoonSame261
import LagoonSunset261
import InletEnd261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin
open Jump.Shoal (Two)
def sunny (f:Coeff):=Sheet.Dusk f ∨ Sheet.Flue f
def known (f:Coeff):=sunny f ∨ Sheet.BayS f ∨ Sheet.OuterHeat f ∨ Sheet.HighHeat f ∨ Sheet.LowHeat f
theorem sun (hp:Sct.Positive g) (hj:JoinedIn U f g) (hs:Two g) (hh:g∈Hopf.plus)
    (hm:(sizes g 0).2≠0) (ho:(field f).cycles.encard=1):sunny f:=by
  have hv:tr g 0^2<4*det g 0:=(occupied_focus (occupied_iff.mpr hm)).2
  have hd:0<det g 0:=by linarith only [hv,sq_nonneg (tr g 0)]
  obtain ⟨a,x,ha,hx,he,hj',hm'⟩:=Rectangle.normal hp hh.1 hd hj.target_mem hs
  have hk:(x*tr g 0)^2<4*a.Δ:=by rw [he,mul_pow];linarith only [mul_pos (sq_pos_of_pos hx) (sub_pos.mpr hv)]
  rw [hm'] at hm
  rcases ha.order with h|h|h
  · exact .inr (ha.split_flue h (mul_pos hx hh.2).le hk (hj.trans hj') hm ho)
  · exact .inl (ha.dusk h.1 (mul_pos hx hh.2).le hk (hj.trans hj') ho)
  exact .inl (ha.dusk h.1 (mul_pos hx hh.2).le hk (hj.trans hj') ho)
theorem align {A:Matrix2} {u:Plane} {c:RChart} (hp:Pushes A u g (Perturb.coefficients c.field))
    (hd:0<determinant A) (hy:0<u.2) (hb:c.g=0) (hq:0<c.q) (hk:c.q<1) (hc:0<c.C)
    (hj:JoinedIn U f g) (hs:Two g) (hh:g∈Hopf.plus) (hm:(sizes g 0).2≠0) (ho:(field f).cycles.encard=1):sunny f:=by
  have hz:=(center hp hh.1).1
  let k:=Sct.frame c u
  have he:=reframe hp hh.1
  have hv:JoinedIn U g k:=he.joined hd hj.target_mem
  have ht:0<tr k 0:=by simpa only [act_zero,add_zero] using hh.2.trans_eq (he.eigenvalues 0).1.symm
  have hy':vel k 0=0:=by simpa only [act_zero,add_zero,hh.1] using he.forward 0
  have hc':Continuous (fun f:Coeff=>tr f 0):=by unfold tr;fun_prop
  have hw:Tendsto (bumped c u) (𝓝[>] (0:ℝ)) (𝓝 k):=by
    simpa only [bump_start hb hz hy] using ((bump_cont c u).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨s,hs',ha,ht⟩:=(eventually_mem_nhdsWithin.and (hw.eventually
    ((keep_size hv.target_mem hy').and (hc'.continuousAt.eventually_const_lt ht)))).exists
  have hk':Sct.Positive (bumped c u s):=⟨Id2,(-s,u.2),bump c u s,id_pos,frame_push (bump_eq hb hz hy s),
    ⟨hq,hk,hc,mul_pos hs' hy⟩,hy⟩
  have hy':vel (bumped c u s) 0=0:=by simp [bumped,Sct.frame,vel,hom]
  obtain ⟨hj',hh⟩:=ha hy'
  have hv':sizes g 0=sizes k 0:=by simpa [act_zero] using he.sizes_eq 0
  rw [hv',←hh] at hm
  exact sun hk' (hj.trans (hv.trans hj')) (hs.along (hv.trans hj')) ⟨hy',ht⟩ hm ho
theorem alone (hf:f∈U) (hh:(sizes f 0).2≠0) (h:(field f).cycles.encard≤1):Fence.Crowd.Only f 0:=by
  obtain ⟨G,hG,hz,hs⟩:=occupied_iff.mpr hh
  intro p hp
  obtain ⟨K,hK,hp'⟩:=hp.showUp.resolve_left (by
    rw [field_trace];intro e;exact (regular_iff _).mp hf (.inl ⟨p,hp.zero,.inr ⟨hp.det,e⟩⟩))
  have he:K=G:=encard_le_one_iff_subsingleton.mp h (Return.orbit_isolated (nonneutral hf) hK) hG
  subst K
  obtain ⟨q,_,_,hq⟩:=FourCycles.periodic_orbit_mark hK
  exact (hq _ ((field_eval _ _).trans hp.zero) hp').trans (hq _ hz hs).symm
end Basin
end Chambers.Sct.Inlet
