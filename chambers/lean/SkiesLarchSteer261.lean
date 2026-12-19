import SkiesLarchBank261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine Chart Trine Wheel
variable {w:Data}
theorem passage (h:v.Placed p w):∃(M:Matrix2)(u:Plane)(s:ℝ),s<0∧Pushes M u (s • w.f) (model p) ∧
    act M w.q+u=vertex p:=by
  let W:=v.normalize p h.go h.quay.A
  have he:W.params=p:=v.exact_model p h.go h.quay.A
  have hm:act (matrix W) (v.map p w.q)+0=vertex p:=by
    rw [mat,h.edge,Deck.edge,v.direct_map h.high.ne',v.scaled h.go h.quay.A,apex p h.quay.A]
  have hf:=v.posture p h.high.ne'
  change Pushes _ _ (v.rf p) _ at hf
  rw [←h.eq] at hf
  have hs:W.change.scale<0:=inv_neg''.mpr v.clock
  have hp:=push_model W
  rw [congrArg model he] at hp

  refine ⟨_,_,_,hs,(TraceWall.frame_scale hf W.change.scale).comp hp,?_⟩
  simpa [Deck.map,act_add,act_comp,add_assoc] using hm
theorem state (h:v.Placed p w):Rest p:=by
  have hr:=h.coast.contrast
  rw [h.coincide] at hr
  obtain ⟨r,he,_⟩:=h.quay.supply
  have hd:=(signs r h.quay.C).2.2
  rw [he,apex p h.quay.A] at hd
  exact ⟨⟨h.quay.A,h.quay.q,h.quay.k,h.quay.C,hr⟩,h.quay.pole,h.quay.back,hd⟩
theorem origin (h:v.Placed p w):∃c>0,grade p= -c*ell w:=by
  obtain ⟨u,hu,he⟩:=h.order_sign
  have hr:=state h
  have hv:=hr.first
  rw [←hr.grade,he] at hv
  refine ⟨_,div_pos (mul_pos (pow_pos hr.freq_pos 3) hu) hr.pos,?_⟩
  field_simp [hr.pos.ne'];linarith only [hv]
theorem steered (h:v.Placed p w) (hj:Bank p):Control (model p) (vertex p):=by
  obtain ⟨M,u,s,hs,he,hm⟩:=passage h
  have hv:Control w.f w.q:=fun N=>⟨pivot h.h h.coast.ht N,(is_coastal h.h (pivot h.h h.coast.ht N) h.south).1⟩
  rw [←hm];exact (hv.stretch hs.ne).push he hj.toRest.toSun.infinity (hj.simple h.quay.opens) (Birch.tags hj.toRest.toSun)
theorem Bank.roof (h:Bank p) (ho:side p false):Bautin.Sky.Upper p:=by
  refine ⟨h.left,h.right,h.toRest.toSun.g_pos,h.down,?_⟩
  intro x hx hy
  obtain ⟨he,hd⟩|⟨he,_⟩:=hx.2.2
  swap;exact he
  have hz:p.field.eval (affine x)=0:=(evalu ..).trans (finite_zero he.ne' hx.2.1).2
  have hp:0<(affine x).2:=lt_of_le_of_ne (div_nonneg hy he.le) (h.upper_zero hz).1.symm
  rw [←field_det,model_field,(h.bay ho).unique _ hp hz] at hd
  exact (hd.not_gt h.positive).elim
theorem offshore (h:Proper v p) (hj:Bank p) (hc:circuit (model p)):Nonempty (Bautin.Sky.Flight p):=by
  obtain ⟨w,hw⟩:=h.install
  obtain ⟨N⟩:=network_of_circuit hc
  have hu:=hj.roof hw.quay.opens
  exact hu.flight (hu.west_knot hj.pos.le ((steered hw hj N).1))
theorem unharmed (h:v.Placed p w) (hj:Bank p) (hk:¬Nonempty (Bautin.Sky.Flight p)):¬circuit w.f:=by
  obtain ⟨M,u,s,hs,he,_⟩:=passage h
  intro hw
  apply hk
  apply offshore (proper h) hj
  apply he.orbital.carry_circuit
  have hv:=scale_circuit (neg_pos.mpr hs) (reverse_circuit hw)
  simpa using hv

theorem newCount (h:v.Placed p w):((field w.f).nest w.q).encard=(p.field.nest (vertex p)).encard:=by
  generalize he:h.coast=k
  have he':k.par=p:=he ▸ h.coincide
  have hu:=k.count
  rw [(k.position h.weak).2,he'] at hu
  exact hu
theorem edge (h:v.Placed p w) (he:((field w.f).nest w.q).Nonempty):∃x,Cross p (vertex p) x:=by
  rw [←encard_pos,newCount h,encard_pos] at he
  exact Birch.turn (state h).zero (state h).pos he

end Chambers.Skies.Median.Haven.Larch