import CorkBelow261
import ShiftOpp261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Bowing
open Twin.Pair
structure Lifts (f g:Coeff) where
  rail:Rail g
  fall:Plane→ℝ
  positive:∀p,0≤rail.L p→0<fall p
  shift:∀p,vel g p=vel f p+(0,fall p*p.2)
  good:∀p,vel g p=0→p.2=0→0≤det g p
namespace Lifts
variable (r:Lifts f g) (h:Guard g K) (hs:∀p∈rim K,vel g p=0→det g p<0)
include r h hs
theorem bounds (hp:p∈closure (inner K)):0≤r.rail.L p:=by
  rcases h.closure_cases hp with hp|hp
  · exact (r.rail.positive h hs hp).le
  exact r.rail.nonneg h hs hp
theorem part:PartialTurn f g K := by
  intro p hp
  have hl:=r.bounds h hs hp
  have hu:vel f p=vel g p-(0,r.fall p*p.2):=eq_sub_of_add_eq (r.shift p).symm
  have hv:wedge (vel g p) (vel f p)=r.fall p*r.rail.c*p.2^2*r.rail.L p:=by
    rw [hu];simp [wedge,r.rail.field,Rail.L,Rail.S];ring
  rw [hv]
  exact mul_nonneg (mul_nonneg (mul_nonneg (r.positive _ hl).le r.rail.scale.le) (sq_nonneg _)) hl
theorem untouched (hp:p∈closure (inner K)) (hv:vel f p=0):p=0:=by
  by_contra hne
  have ht:=r.positive _ (r.bounds h hs hp)
  have hz:vel g p=(0,r.fall p*p.2):=by rw [r.shift,hv,zero_add]
  have hm:vel g p≠0:=by
    intro hh
    rcases h.closure_cases hp with hp|hp
    · exact spin_move (h.positive hp hne) hh
    have hx:r.fall p*p.2=0:=congrArg Prod.snd (hz.symm.trans hh)
    exact (hs _ hp hh).not_ge (r.good _ hh ((mul_eq_zero.mp hx).resolve_left ht.ne'))
  have hx:p.2≠0:=by intro he;apply hm;simp [hz,he]
  have hg:=congrArg Prod.fst hz
  rw [r.rail.field] at hg
  have he:r.rail.L p=0:=(mul_eq_zero.mp hg).resolve_left (mul_ne_zero (neg_ne_zero.mpr r.rail.scale.ne') hx)
  rcases h.closure_cases hp with hp|hp
  · exact (r.rail.positive h hs hp).ne' he
  exact hm (r.rail.contact h hs hp he)
theorem powers (he:0<tr g 0) (hz:vel f 0=0) (hd:0<det f 0) (ht:0<tr f 0)
    (hg:(zeros g).Finite) (hf:(zeros f).Finite):Tests.At f 0:=by
  have hu:=r.part h hs
  have ha:=inward_rotor h.toRotor he hz hd ht
    (Filter.Eventually.mono ((inner_open h.finiteSize.isClosed).mem_nhds h.origin) (fun _ hp=>hu _ (subset_closure hp)))
  obtain ⟨z,hz',hw,_⟩:=h.winds_within ha ⟨hz,hd,ht⟩ hu hg
  obtain ⟨G,hG,hp⟩:=hz'.loop hf (fun _ hp hv=>hz'.outside (r.untouched h hs (hw hp) hv ▸ hp))
  exact ⟨hz,hd,.inr ⟨G,hG,h.center (hp.trans hw) hG (fun _ hp=>r.untouched h hs (subset_closure hp))⟩⟩
omit h hs in
theorem bare (he:0<tr g 0) (hz:vel f 0=0) (hd:0<det f 0) (ht:0<tr f 0)
    (hh:0<det g 0) (hg:(zeros g).Finite) (hf:(zeros f).Finite)
    (hr:Node.Focus (jac g 0)→Rotor g) (hn:¬Tests.At f 0):Absent g 0:=by
  constructor
  · exact fun hv _ hk _=>hn (r.powers (hk.guard (hr hv) hh) (fun p hp=>hk.knots _ hp.1) he hz hd ht hg hf)
  intro hv
  have hi:Node.Focus (jac g 0):=by rw [Node.Focus,trace_jac,determinant_jac];exact Fence.Crowd.focal hv
  obtain ⟨G,hG,hm⟩:=hv.showUp.resolve_left (by rw [field_trace];exact he.ne')
  have hk:=RegularRim.of_orbit hG
  exact hn (r.powers (periodic_guard (hr hi) hh hG hm) (fun _ hp hv=>(hk _ hp hv).elim) he hz hd ht hg hf)
end Lifts
end Bowing
end Chambers.Sct.Inlet
