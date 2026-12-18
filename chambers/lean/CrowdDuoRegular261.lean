import CrowdDoubled261
/-! Double traps in this sector require no genericity qualifications.
Adapted from SpokeBands261, using the strict tilt forced by CrowdDoubled261. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
open Offset (Raw)
variable {f g k : Coeff} {K H G : Set Plane} {p : Raw} {A : Matrix2} {u : Plane}

theorem Model.reverse_bound {m : Plane} (h : Model p) (hg : p.g<0) (hb : 0<p.B)
    (hy : 0<m.2) (ht : tr p.make m≠0) : Tests.Ceiling (field p.make) m := by
  have he := Ascend.west_ceiling (p:=Tests.right p) (m:=Tests.X m)
    h.lo h.hi (neg_neg_of_pos hb) (neg_pos.mpr hg) hy (by rw [Tests.right_trace];exact neg_ne_zero.mpr ht)
  rw [←Tests.mx_formula] at he
  apply Tests.Ceiling.unscale (by norm_num : (-1:ℝ)≠0)
  simpa only [neg_one_smul] using Tests.Ceiling.unpush (Tests.map_right p) he

theorem Model.reversed_clear {m s : Plane} (h : Model p) (hs : SimpleZeros p.make)
    (hg : p.g<0) (hb : 0≤p.B) (ha : Tests.At p.make m) (hy : 0<m.2)
    (hz : vel p.make s=0) (hd : det p.make s<0) (hu : 0<s.2) : Clear p.make m := by
  have k := Tests.map_right p
  apply Clear.rev
  apply Clear.pull k
  rw [Tests.mx_formula]
  apply raw_clear (h.mirror.oval (neg_pos.mpr hg)) (Wheel.simple_push k (Wheel.simple_rev hs)) ha.mirror hy
    (s:=Tests.X s) _ _ hu (.inr (neg_nonpos.mpr hb))
  · rw [←Tests.mx_formula,k.forward,Node.neg_vel,hz,neg_zero,act_zero]
  rwa [Tests.right_det]

namespace Doubled
variable (h : Doubled f)
include h
theorem core (a : Pushes A u f p.make) (hA : 0<determinant A) (ho : Model p) :
    Clear f 0 ∧ Check f 0 ∧ Tests.Ceiling (field f) 0 := by
  obtain ⟨hg,hb⟩ := h.chart a hA
  have hv := h.at_mark.push a
  have hy := rotor_high a hA h.rotor
  have ht := h.trace.trans_eq (a.eigenvalues 0).1.symm
  have hs := Wheel.simple_push a h.simple
  have hf := h.full.push a
  obtain ⟨s,hz,hd⟩ := h.post
  let z := act A s+u
  have he : vel p.make z=0 := by rw [a.forward,hz,act_zero]
  have hu : Chambers.det p.make z<0 := (a.eigenvalues s).2.trans_lt hd
  have hk : 0<z.2 := by
    rcases lt_trichotomy z.2 0 with hh|hh|hh
    · exact (hg.not_gt (ho.forward hs hf hb.ne' hv hy ht he hu hh)).elim
    · have hw := (rectangular _).xy he
      change z.1*z.2= -p.g at hw
      rw [hh,mul_zero] at hw;linarith only [hw,hg]
    exact hh
  exact ⟨Clear.pull a (ho.reversed_clear hs hg hb.le hv hy he hu hk),
    Check.pull a (mark_check ho hg.ne hb.ne' hf hv hy),Tests.Ceiling.unpush a (ho.reverse_bound hg hb hy ht.ne')⟩

theorem data : Clear f 0 ∧ Check f 0 ∧ Tests.Ceiling (field f) 0 := by
  obtain ⟨a,b,ht,hk⟩ := Node.has_Q (Node.Elliptic.delta_negative h.inf h.unique)
  have hv : TurnBase f a b := ⟨h.inf,h.lead,h.unique,ht,hk⟩
  exact h.core hv.push hv.direct hv.model
theorem surrounds : Alone f 0 := h.data.1.alone
theorem no_neutral : ¬neutral f := (h.data.2.1 h.trace.ne' h.pair.forced).no_neutral h.surrounds

theorem precisely {I J : Set Plane} (he : ¬neutral f) (hc : Tests.Ceiling (field f) 0)
    (hI : (field f).PeriodicOrbit I) (hJ : (field f).PeriodicOrbit J) (hn : I≠J) :
    (field f).nest 0={I,J} := by
  have hm (G) (hg : (field f).PeriodicOrbit G) : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hg,(field_eval _ _).trans h.rotor.base,h.surrounds _ hg⟩
  have hs : {I,J}⊆(field f).nest 0 := pair_subset (hm _ hI) (hm _ hJ)
  symm;apply (toFinite ({I,J}:Set (Set Plane))).eq_of_subset_of_encard_le hs
  rw [encard_pair hn];exact hc

theorem no_exterior (b : Bands f g k K H) 
    (hG : (field f).PeriodicOrbit G) (hE : G⊆(inner K)ᶜ) : False := by
  obtain ⟨I,J,hI,hi,hi',hJ,hj,hj',hn⟩ := b.forces h.rotor h.det h.trace h.finite
  have he := h.no_neutral
  have hm := h.precisely he h.data.2.2 hI hJ hn
  have hs : G∈(field f).nest 0 :=
    ⟨Return.orbit_isolated he hG,(field_eval _ _).trans h.rotor.base,h.surrounds G hG⟩
  rw [hm] at hs
  rcases hs with rfl|hs
  · exact b.outside h.rotor h.det hI hi hi' hE
  have hs : G=J := hs
  subst G
  obtain ⟨z,_,_,_,rfl⟩ := hJ
  exact hE (mem_range_self 0) (hj' (mem_range_self 0))

theorem no_network (n : Guard f G) (hs : Separate f G) : False := by
  obtain ⟨g,k,K,H,hb⟩ := h.bands
  obtain ⟨p,hp,he⟩ := n.knot hs
  have hn := n.nonzero hp.1
  obtain ⟨r,hr,hq⟩ := hb.big.point hn
  have hl : r<1 := by
    by_contra! ht
    apply hn
    apply hb.push.sole _ he
    rcases ht.eq_or_lt with ht|ht
    · rw [←ht,one_smul] at hq
      exact Guard.rim_closure hq
    have hh := rim_inner hq ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ ht⟩
    rw [inv_smul_smul₀ hr.ne'] at hh
    exact subset_closure hh
  have hm := h.near.and (hb.near h.rotor)
  have hv : Tendsto (fun d => bias f (-d)) (𝓝[>] (0:ℝ)) (𝓝 f) := by
    simpa only [neg_one_mul] using bias_limit f (-1)
  obtain ⟨d,hd,hm⟩ := (eventually_mem_nhdsWithin.and (hv.eventually (eventually_eventually_nhds.mpr hm))).exists
  let F := bias f (-d)
  have hz : vel F 0=0 := (h.rotor.biased _).base
  obtain ⟨h₁,h₂⟩ := hm.self_of_nhds
  have h₁ := h₁ hz
  have h₂ := h₂ hz
  have ho : Out f F G := by
    intro q hq
    refine ⟨d,hd,?_⟩
    rw [show F=bias f (-d) from rfl,bias_vel]
    module
  obtain ⟨J,hJ,hout,_⟩ := ho.pull_shell n h₁.rotor h₂.big h₂.out.exits h₁.finite
    (rim_inner hp ⟨hr.le,hl⟩) (fun e => inner_ne e hq.1)
  exact h₁.no_exterior h₂ hJ hout


theorem safe : Wheel.Safe f 0 := fun _ ha hs=>h.no_network (ha.guard h.rotor h.det) hs
theorem regular : f∈U := (regular_iff _).mpr fun he=>he.elim (h.data.1.finite h.simple h.trace.ne')
    (fun he=>he.elim h.inf (fun he=>he.elim h.no_neutral (h.data.1.free h.inf h.unique h.simple h.full h.rotor.base h.det h.safe)))
theorem count : (sizes f 0).2=2 := by
  obtain ⟨I,J,hI,_,hJ,_,hn⟩ := h.pair
  change ((field f).nest 0).encard=2
  rw [h.precisely h.no_neutral h.data.2.2 hI hJ hn,encard_pair hn]
end Doubled
end Chambers.Fence.Crowd
