import PorticoSmall261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
def Quiet (f:Coeff):=¬∃G,(field f).PeriodicOrbit G
def Blank (f:Coeff):=Quiet f ∧ ¬circuit f
lemma Quiet.safe (h:Quiet f) (he:vel f 0=0):¬Fall f:=by
  rintro ⟨x,hx,hr,_⟩
  obtain ⟨G,_,hG⟩:=hx.orbit ((field_eval ..).trans he) hr
  exact h ⟨_,hG.periodic⟩
theorem anchored (hr:Corners.Room f 0) (ha:Wheel.Rotor f) (hc:¬Blank f):∃K,Guard f K ∧ Carrier f K:=by
  have hz:∃m K,vel f m=0 ∧ Node.Focus (jac f m) ∧ Anchored f m K:=by
    rcases not_and_or.mp hc with h|h
    · obtain ⟨G,hG⟩:=not_not.mp h
      obtain ⟨z,T,hz,_⟩:=Chambers.Lift.of_periodic hG
      exact carrier_of_closed hz
    obtain ⟨N⟩:=network_of_circuit (not_not.mp h)
    obtain ⟨p,K,hp,hf,hk,_⟩:=anchored_network (N.interior hr.inf (by rw [hr.low];norm_num)) hr.simple hr.inf hr.zero hr.det
    exact ⟨p,K,hp,hf,hk⟩
  obtain ⟨p,K,hp,ha',hK⟩:=hz
  have he:=hr.unique hp (focus_index ha').le
  subst p;exact ⟨K,hK.guard ha hr.det,hK.toCarrier⟩
namespace Data
variable {u z:Data} {P:ℝ→Coeff} {r:ℝ}
structure Spent (u z:Data) (r:ℝ):Prop where
  sign:∀p,0≤cost u z r p
  axes:∃v w : Plane,v≠0 ∧ w≠0 ∧ ∀p,cost u z r p=0 →wedge v p=0 ∨ wedge w p=0
  cold:∀p,vel (model u) p=0→p.2<0→cost u z r p=0
lemma no_flat (h:a u≠0) (hz:vel (model u) p=0) (ht:tr (model u) p=0):p=0:=by
  rw [trace] at ht
  have he:=congrArg Prod.fst hz
  simp [model,vel,hom,ht,h] at he
  exact Prod.ext he ht
lemma home (h:leadingTag (model u)= -2):Corners.Room (model u) 0:=⟨h,zero,by rw [det0];norm_num⟩
lemma network (hg:Guard (model u) K) (hk:Carrier (model u) K) (hl:leadingTag (model u)= -2)
    (hs:score u≠0) (ha:a u≠0) (ht:Spark (model u) K) (hw:Spent u z r):
    Fall (model u) ∨ Current (model u) (delta z) (pose (torsion u z r) r) K:=by
  by_cases hh:Hot (model u) K
  · exact .inl (hh.fall (home hl) hg ht good fun _=>no_flat ha)
  unfold Hot at hh;push Not at hh
  obtain ⟨p,hp,he,ht⟩:=hh
  have hv:p.2<0:=(trace ▸ ht).lt_of_ne (fun hv=>hg.nonzero hp.1 (no_flat ha he (trace.trans hv)))
  right
  apply current hg hw.sign hw.axes
  intro q hq hh
  have heq:=Rotor.unique hg hk hl hs hq.1 hp.1 hh he
  subst q;exact ⟨hw.cold _ he hv,hv.ne⟩
lemma pilot (hl:leadingTag (model u)= -2) (hs:0<score u) (ha:a u≠0) (hw:Spent u z r)
    (ht:P t=model u) (hd:HasDerivAt P (delta z) t)
    (hn:∃ᶠs in 𝓝[<] t,(0:Plane)∈(field (P s)).good ∧ ¬Fall (P s)):Blank (model u):=by
  have hr:=home hl
  have hp (K:Set Plane) (hg:Guard (model u) K):Spark (model u) K:=lit hg trace hr.det (first.symm ▸ hs)
  have hh (K:Set Plane) (hg:Guard (model u) K) (hc:Current (model u) (delta z) (pose (torsion u z r) r) K):False:=by
    obtain ⟨s,⟨hm,hs⟩,he⟩:=(hn.and_eventually (along hc hg hr.simple (Zeros.finite (leading_of_good_infinity hr.inf) hr.simple) (hp _ hg) ht hd)).exists
    exact hs (he hm)
  have hq:Quiet (model u):=by
    rintro ⟨G,hG⟩
    have hg:=periodic_guard rot hr.det hG (hr.surround hG)
    exact hh _ hg (current hg hw.sign hw.axes (fun _ hp he=>(RegularRim.of_orbit hG _ hp he).elim))
  by_contra hn
  obtain ⟨K,hg,hk⟩:=anchored hr rot hn
  exact (network hg hk hl hs.ne' ha (hp _ hg) hw).elim (hq.safe zero) (hh _ hg)
end Data
end Chambers.Portico
