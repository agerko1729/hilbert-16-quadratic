import LagoonOnly261
import InletTrap261

/-! A marked focus together with a local exclusion at all other stations. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Fence.Crowd (Only)
open Node.Elliptic (Related Trap)
structure Port (f:Coeff):Prop where
  rotor:Rotor f
  positive:0<det f 0
  simple:SimpleZeros f
  inf:¬badInfinity f
  lead:leadingTag f=0
  uniform:Uniform f
namespace Port
variable (h:Port f)
include h
theorem hl:LeadingRegular f:=leading_of_good_infinity h.inf
theorem only:Only f 0:=h.uniform.only h.rotor.base
theorem rim (hc:circuit f):∃K,Guard f K ∧ Separate f K:=by
  obtain ⟨N⟩:=network_of_circuit hc
  obtain ⟨q,K,hz,hf,hK,hh⟩:=anchored_network (N.interior h.inf (by rw [h.lead];norm_num)) h.simple h.inf h.rotor.base h.positive
  rcases eq_or_ne q 0 with rfl|hn
  · exact ⟨K,hK.guard h.rotor h.positive,hh⟩
  exact ((h.uniform.away h.rotor.base h.positive hn).safe h.simple h.inf hz hf _ hK hh).elim
theorem clean (ht:tr f 0=0) (he:∀K,¬Guard f K):Hopf.Clean f 0:=by
  refine ⟨h.rotor.base,h.positive,ht,h.simple,h.inf,?_,?_,h.only.only⟩
  · intro hc
    obtain ⟨K,hK,_⟩:=h.rim hc
    exact he _ hK
  intro z T hz
  exact he _ (periodic_guard h.rotor h.positive hz.projects (h.only.around _ hz.projects))
theorem clear (hc:¬circuit f):Bridge.Clear f:=by
  have ht:Continuous (fun g:Coeff=>(g,(0:Plane))):=by fun_prop
  filter_upwards [(ht.tendsto _).eventually (h.only.near_finite h.inf h.simple h.rotor.base),good_infinity_persists h.inf,
    Limit.simple_no_circuit h.simple h.inf hc] with k hs hi hc hk
  exact ⟨hs hk.1 hk.2.ne',hi,hc⟩
theorem traced (hc:¬circuit f) (hb:Trap f):Traced f:=by
  filter_upwards [hb.birth h.rotor h.hl h.simple h.positive,h.uniform,h.clear hc] with k hh hs he hk
  have hs:=hs hk.1
  obtain ⟨hf,hi,hc⟩:=he hk
  refine ⟨hf,hi,hc,fun hu=>(regular_iff _).mpr ?_⟩
  rintro (e|e|e|e)
  · exact hf e
  · exact hi e
  · exact (hu.clean hk.1 hk.2 ((hh hk).robust hf hi hc hs.around)).no_neutral hs.around e
  exact hc e
theorem flip:Port (reverse f):=by
  refine ⟨⟨(Hold.reverse_base _).mpr h.rotor.base,?_⟩,?_,?_,reverse_infty (by rw [reverse_twice];exact h.inf),?_,h.uniform.flip⟩
  · intro p hp
    have he:initial (reverse f) p=initial f (flipY p):=by simp [initial,reverse,reflect,jac,wedge,act,flipY];ring
    rw [he];exact h.rotor.rot _ (fun e=>hp (by rw [←flipY_twice p,e,flipY_zero]))
  · rw [←flipY_zero,Hold.reverse_area];exact h.positive
  · intro p hz
    rw [←flipY_twice p] at hz ⊢
    rw [Hold.reverse_area];exact h.simple _ ((Hold.reverse_zero _ _).mp hz)
  have he:leadResultant (reverse f)=leadResultant f:=by
    simp [leadResultant,Binary.resultant,reverse,reflect];ring
  have hl:=h.lead
  change (if leadResultant f<0 then _ else 0)=0 at hl
  change (if leadResultant (reverse f)<0 then _ else 0)=0
  rw [he];split_ifs at hl ⊢ <;> norm_num at *
end Port
end Lagoon

namespace Sheet.Valid
variable {a:Sheet} (h:a.Valid)
include h
theorem positive (hu:0<a.u) (t:ℝ):Lagoon.Positive (a.F t):=by
  intro p hp
  have hv:=h.root hp
  have hr:0<1-p.1:=by
    simp only [poles,mem_insert_iff,mem_singleton_iff] at hv
    rcases hv with hv|hv|hv|hv <;>rw [hv]
    · exact one_pos
    · exact hu
    · exact hu.trans h.sorted.1
    exact hu.trans h.sorted.2.2
  rw [←(a.read hp).2]
  simp [F,point,jac];exact sub_pos.mp hr
theorem port (hu:0<a.u) (ht:t^2<4*a.Δ):Lagoon.Port (a.F t):=by
  have hi:=(h.range t).sector.infty
  exact ⟨h.rotor ht,h.hp t,h.simple t,hi.1,hi.2.2,(h.positive hu t).uniform (h.rotor ht) hi.1 (h.simple t)⟩
end Sheet.Valid
end Chambers.Sct.Inlet
