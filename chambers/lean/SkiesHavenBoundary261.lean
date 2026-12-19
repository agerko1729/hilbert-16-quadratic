import SkiesHavenInstall261
import SkiesHavenUnique261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck.Installed
variable {v:Deck} {p:Params} {w:Data} (h:v.Installed p w)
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
  obtain ⟨r,hd,_⟩:=h.quay.supply
  obtain ⟨hw,_,hs⟩:=h.order r hd
  have he:h.pole.Y w.B<h.pole.Y w.A:=by
    unfold Pole.Y
    rw [←w.seat,←w.pole,hs,hw,h.pole_map,Deck.edge,Deck.edge,v.direct_map h.high.ne',v.direct_map h.high.ne']
    exact mul_lt_mul_of_pos_left r.bc v.hs
  have hd:=h.pole.diffY h.h.posB.ne' h.h.posA.ne'
  have hz:0<w.A*w.B-h.pole.z:=by
    have hi:=mul_neg_of_neg_of_pos (sub_neg.mpr he) (mul_pos h.h.posB h.h.posA)
    rw [hd,show h.pole.σ=1 from rfl,one_mul] at hi
    linarith only [neg_of_mul_neg_right hi (sub_nonneg.mpr h.h.hA.le)]
  have hv:0<h.pole.j:=by simpa only [show h.pole.σ=1 from rfl,one_mul] using h.pole.join h.h
  have hi:=mul_pos hz (add_pos (mul_pos (sub_pos.mpr h.h.k) (mul_pos h.h.posA h.h.posB)) hv)
  rw [←h.pole.factor,poly_B] at hi
  exact pos_of_mul_pos_right hi (mul_pos h.h.posA h.h.posB).le
theorem south:test w<0:=by
  apply neg_of_mul_neg_left _ (posA h.h).le
  have he:0<Coast.bar w:=(Coast.flat_bar h.h h.weak) ▸ h.boundary
  have hi:=mul_pos h.h.hC (posB h.h)
  unfold Coast.bar Median.a Median.b test at *
  linarith only [he,hi]
theorem coast:h.pole.Shore:=⟨h.h,Coast.weak_turn h.h h.weak,.inl ⟨rfl,h.boundary⟩⟩
end Deck.Installed
end Chambers.Skies.Median.Haven