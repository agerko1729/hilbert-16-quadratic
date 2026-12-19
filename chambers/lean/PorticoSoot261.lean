import PorticoTaut261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Hinge.Pier (meter)
open Ascend.Basin (Mark)
variable {M:Matrix2} {m:Plane} {s:ℝ}
structure Hearth (g:Coeff) (m:Plane):Prop where
  room:Corners.Room g m
  flat:tr g m=0
  dir:Hinge.Direct g m
  varying:∃v,tr g v≠0
  unique:UniqueFlat g m
  taut:Taut g m
lemma direct_push (hh:Hinge.Direct f m) (hk:Pushes M w f g) (hd:0<determinant M):Hinge.Direct g (act M m+w):=by
  intro v hn
  rw [←act_inv M v hd.ne'] at hn ⊢
  rw [Hinge.spin_push hk]
  exact mul_pos hd (hh _ (fun he=>hn (by rw [he,act_zero])))
lemma Hearth.push (h:Hearth f m) (hk:Pushes M w f g) (hd:0<determinant M):Hearth g (act M m+w):=by
  obtain ⟨p,hp⟩:=h.varying
  have he:Pushes M w ((1:ℝ) • f) g:=by rw [one_smul];exact hk
  exact ⟨⟨Hinge.Map.low ⟨_,_,hk,hd⟩ h.room.low,Hinge.zero_push hk h.room.zero,h.room.det.trans_eq (hk.eigenvalues m).2.symm⟩,
    (hk.eigenvalues m).1.trans h.flat,direct_push h.dir hk hd,⟨act M p+w,(hk.eigenvalues p).1.trans_ne hp⟩,
    h.unique.advance one_ne_zero he,h.taut.push hk⟩
def Branded (f:Coeff) (m:Plane):=∃(b:FourCycles.Params) (s:ℝ) (M:Matrix2) (z:Plane),
    Mark b ∧ 0<s ∧ Pushes M z (s • f) (Bautin.model b) ∧ act M m+z=Ascend.vertex b
lemma Branded.pull (hk:Pushes M w f g) (h:Branded g (act M m+w)):Branded f m:=by
  obtain ⟨b,s,N,z,hm,hs,he,hh⟩:=h
  exact ⟨b,s,_,_,hm,hs,(Hinge.Pier.rescale hk s).comp he,by rwa [act_comp,←add_assoc,←act_add]⟩
lemma Branded.check (h:Branded f m) (ht:∀v,v≠0→meter f m v≤0): (∃v,v≠0 ∧ meter f m v=0) ∧ ¬neutral f:=by
  obtain ⟨b,s,N,z,hm,hs,he,hh⟩:=h
  let v:=act (inv N) (1,0)
  have hv:act N v=(1,0):=act_inv _ _ he.nonsingular
  have hn:v≠0:=by intro h;rw [h,act_zero] at hv;exact zero_ne_one (congrArg Prod.fst hv)
  have hj:=Hinge.Pier.meter_push he m v
  rw [hh,hv,meter_scale',Hinge.Pier.measured hm] at hj
  have hp:=pow_pos hm.freq_pos 3
  have ht:=mul_nonpos_of_nonneg_of_nonpos (pow_pos hs 5).le (ht _ hn)
  have hu:=mul_nonneg hp.le hm.nonneg
  have hc:=le_antisymm (hj.trans_le ht) hu
  refine ⟨⟨v,hn,(mul_eq_zero.mp (hj.symm.trans hc)).resolve_left (pow_ne_zero _ hs.ne')⟩,fun h=>?_⟩
  obtain ⟨G,P,r,hr,hd⟩:=(Return.neutral_iff_return _).mp (he.orbital.carry_neutral (Bautin.neutral_scale hs.ne' h))
  rw [Ascend.model_field] at hr
  exact (hm.strict ((mul_eq_zero.mp hc).resolve_left hp.ne') hr).ne' hd
namespace Compass
variable {u:Offset.Raw}
lemma left_bound (h:Hearth u.make m) (ho:Hinge.Order u):-(1/2)<u.q:=by
  refine lt_of_le_of_ne ho.1 ?_
  intro he
  have hh:0≤(1-u.q)*(1+2*u.q)^2*u.C+u.q*(1+u.q)*u.B^2:=ho.2.2
  rw [←he] at hh
  have hb:u.B=0:=by nlinarith only [hh]
  obtain ⟨p,hp⟩:=h.varying
  have hv:=h.flat
  simp [tr,Offset.Raw.make,←he,hb] at hp hv
  apply hp;linarith only [hv]
lemma mark (h:Hearth u.make m) (ho:Hinge.Order u) (hc:u.make∈closure {g|Coal g}):Branded u.make m:=by
  have hv:0<m.2:=Hinge.Aligned.height (fun v hn _=>h.dir _ hn)
  obtain ⟨w,hs,he,hm⟩:=Coal.mark hc (left_bound h ho) ho.2.1 (Hinge.positive h.room.low) hv
    h.room.zero h.flat (h.taut.g_ne h.room.zero h.flat hv) h.unique
  exact ⟨_,_,_,_,hm,hs,Ascend.push_model w,he⟩
end Compass
end Chambers.Portico
