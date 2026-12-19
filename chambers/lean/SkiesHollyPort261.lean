import SkiesHollyVane261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Deck
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
open Chart Wheel
open Holly (Span)
variable (v:Deck) {p:Params} {x y:ℝ}

open Bautin (model)
namespace Vane
variable {v} {m:Plane} {w:Data} (h:v.Vane p m w)
include h
def pole:Pole w:=⟨v.z p,1,Or.inl rfl,mul_pos zero_lt_one (mul_pos v.tilt h.high),by
  unfold poly;rw [h.shear,h.area',h.k];unfold j z Deck.left;ring⟩
theorem pole_j:h.pole.j=v.j p:=by
  change (w.k-1)*v.z p+w.m=_
  rw [h.shear,h.k];unfold j z Deck.left;ring
theorem pole_l:h.pole.l=v.L p:=by
  unfold Pole.l;rw [h.k,h.pole_j];change v.K*v.z p+v.j p=_
  unfold j;ring
theorem DD:w.D=v.D p:=by rw [←h.h.grad,h.eq];rfl
theorem pole_H:h.pole.H=v.H p:=by
  unfold Pole.H;rw [h.DD,h.eq,h.pole_l]
  change -(v.D p*v.z p+(-v.H p*v.j p-v.A p*v.z p))/v.L p=_
  apply (div_eq_iff h.high.ne').mpr
  unfold j A;ring
theorem pole_M:h.pole.M=v.M p:=by
  unfold Pole.M;rw [h.k,h.pole_j]
  simp only [pole,one_mul,M]
theorem pole_offset:h.pole.off=v.shift p:=by
  unfold Pole.off;rw [h.k,h.pole_H,h.DD]
  simp only [pole,one_mul,shift,A]
theorem pole_map:h.pole.map=v.map p:=by
  unfold Pole.map;rw [h.pole_M,h.pole_offset];rfl
theorem pole_raw:h.pole.raw=v.raw p:=by
  have hi:=h.pole.frame h.h
  rw [h.pole_M,h.pole_offset,h.eq] at hi
  have he:=hi.unique (v.posture p h.high.ne')
  let f:=fun u:Coeff=>(⟨u 3,u 4,u 5,u 1,u 2,u 0,u 6⟩:Raw)
  exact congrArg f he
theorem boundary:0<(hi w).δ:=by
  obtain ⟨hw,_,hs⟩:=h.order
  have he:h.pole.Y w.B<h.pole.Y w.A:=by
    unfold Pole.Y
    rw [←w.seat,←w.pole,hs,hw,h.pole_map,Deck.edge,Deck.edge,v.direct_map h.high.ne',v.direct_map h.high.ne']
    exact mul_lt_mul_of_pos_left h.row.bc v.hs
  have hd:=h.pole.diffY h.h.posB.ne' h.h.posA.ne'
  have hz:0<w.A*w.B-h.pole.z:=by
    have hi:=mul_neg_of_neg_of_pos (sub_neg.mpr he) (mul_pos h.h.posB h.h.posA)
    rw [hd,show h.pole.σ=1 from rfl,one_mul] at hi
    linarith only [neg_of_mul_neg_right hi (sub_nonneg.mpr h.h.hA.le)]
  have hv:0<h.pole.j:=by simpa only [show h.pole.σ=1 from rfl,one_mul] using h.pole.join h.h
  have hi:=mul_pos hz (add_pos (mul_pos (sub_pos.mpr h.h.k) (mul_pos h.h.posA h.h.posB)) hv)
  rw [←h.pole.factor,poly_B] at hi
  exact pos_of_mul_pos_right hi (mul_pos h.h.posA h.h.posB).le

open Ascend Ascend.Basin in
theorem port:Nonempty (Ash.Port w.f w.q (model p) m):=by
  let W:=v.normalize p h.go h.span.pos
  have he:W.params=p:=v.exact_model p h.go h.span.pos
  have hm:act (matrix W) (v.map p w.q)+0=m:=by
    rw [mat,h.edge,Deck.edge,v.direct_map h.high.ne',v.scaled h.go h.span.pos,←h.mark]
  have hf:=v.posture p h.high.ne'
  change Pushes _ _ (v.rf p) _ at hf
  rw [←h.eq] at hf
  have hs:W.change.scale<0:=inv_neg''.mpr v.clock
  have hp:=push_model W
  rw [congrArg model he] at hp

  refine ⟨_,_,_,hs,?_,(TraceWall.frame_scale hf W.change.scale).comp hp,?_⟩
  · rw [det_comp,←h.pole_M]; apply mul_neg_of_neg_of_pos _ (h.pole.direct h.h)
    change W.change.scale*W.s⁻¹-0*0<0
    simpa using mul_neg_of_neg_of_pos hs (inv_pos.mpr W.hs)
  simpa [Deck.map,act_add,act_comp,add_assoc] using hm

theorem turns:tr w.f w.q^2≤4*det w.f w.q:=by rw [h.eq,h.edge];exact h.focus
theorem control:Control (model p) m:=by
  obtain ⟨g⟩:=h.port
  have he:Control w.f w.q:=by
    intro N
    have hn:=Coast.pivot' h.h h.turns N
    refine ⟨hn,?_⟩
    rcases circuit_type h.h hn with he|he|he
    · exact (h.boundary.not_gt he.2.2).elim
    · exact he.1
    exact (h.boundary.ne' he.2).elim
  have hx:=(he.stretch g.time.ne).push g.push h.span.sun.infinity h.span.simple (Birch.tags h.span.sun)
  rwa [g.point] at hx
end Vane
end Chambers.Skies.Median.Haven.Deck