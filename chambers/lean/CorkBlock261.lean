import CorkRoll261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
structure Block (f:Coeff):Prop where
  rotor:Rotor f
  positive:0<det f 0
  simple:SimpleZeros f
  inf:¬badInfinity f
  lead:leadingTag f=0
theorem Block.flip (h:Block f):Block (reverse f):=by
  refine ⟨flip_rotor h.rotor,by rw [flip_det];exact h.positive,flip_simple h.simple,
    reverse_infty (by rw [reverse_twice];exact h.inf),?_⟩
  have he:leadResultant (reverse f)=leadResultant f:=by
    simp [leadResultant,Binary.resultant,reverse,reflect];ring
  have hl:=h.lead
  change (if leadResultant f<0 then _ else 0)=0 at hl
  change (if leadResultant (reverse f)<0 then _ else 0)=0
  rw [he];split_ifs at hl ⊢ <;> norm_num at *
theorem Block.sparse (h:Block f) (he:Face (reverse f)) (hv:OpenShallow (reverse f))
    (hn:f 9=0) (ht:0≤tr f 0):Thin f:=by
  have hb:∀ᶠ k in 𝓝 f,k 9=0 → k 5≠0 ∧ (k∈Hopf.plus → Bridge.dual k≠0 → noPair k):=by
    filter_upwards [(reverse_cont.tendsto f).eventually (he.near.and hv)] with k hh hk
    have he:=hh.1 (by simp [reverse,reflect,hk])
    refine ⟨by simpa [reverse,reflect] using he.vertical,fun ht hk=>?_⟩
    have hz:=(Hold.reverse_base _).mpr ht.1
    have hy:=bounded_pair he (by rwa [reverse_dual,neg_ne_zero]) (hh.2 he) hz
      (by rw [reverse_tr];exact neg_neg_of_pos ht.2)
    simpa only [reverse_twice] using reverse_thin hy
  have hl:=leading_of_good_infinity h.inf
  have hv:Tendsto (bias f) (𝓝[>] (0:ℝ)) (𝓝 f):=by simpa only [one_mul] using bias_limit f 1
  filter_upwards [self_mem_nhdsWithin,hv.eventually (Zeros.simple_persists hl h.simple),hv.eventually (nearby hl h.simple h.positive),
    hv.eventually (good_infinity_persists h.inf),hv.eventually (eventually_eventually_nhds.mpr hb)]
    with t ht' hq hp hi he
  let g:=bias f t
  have hg:0<tr g 0:=by rw [show g=bias f t from rfl,bias_tr];exact add_pos_of_nonneg_of_pos ht (mul_pos two_pos ht')
  have hG:Tendsto (tilt g) (𝓝 0) (𝓝 g):=by simpa only [tilt_base] using (tilt_cont g).tendsto 0
  refine ⟨leading_of_good_infinity hi,hq,hp.2,?_⟩
  apply ((Bridge.dual_tilt (f:=g) hn hi (he.self_of_nhds hn).1).and_eventually (hG.eventually he)).mono
  rintro v ⟨hv,ha⟩
  exact (ha hn).2 ⟨((h.rotor.biased t).tilted v).base,(tilt_trace _ _).symm ▸ hg⟩ hv

theorem Thin.collide (h':Thin g) (h:Block g) (ht₀:0≤tr g 0)
    (ha : Advance g k) (hg : Guard k K)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Inside (bias g (2*t)) K) : False := by
  obtain ⟨t,ht,⟨hl,hs,hd,hn⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and ((h').and hh)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos ht₀ (mul_pos two_pos ht)
  exact hn (ha.conflict_tilt hg ht hH hR hp hp' hv h.rotor ht' hl hs hd)


theorem Thin.erase (h':Thin g) (h:Block g)
    (ht : tr g 0=0) (hp : Hopf.first g 0<0) : ∀K,¬Guard g K := by
  intro K hK
  apply h'.collide h ht.ge ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩ hK
  have hh := weak_birth h.rotor.base ht h.positive (t:=2) (by linarith only [hp])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  have hv := nearby (leading_of_good_infinity h.inf) h.simple h.positive
  filter_upwards [hh,(bias_limit g 2).eventually hv] with t hh hv
  obtain ⟨G,hG,hsub⟩ := hh
  have hb := periodic_guard (h.rotor.biased _) hv.2 hG.1.1.1 hG.1.2.2
  have hr := RegularRim.of_orbit hG.1.1.1
  obtain ⟨r,_,hq⟩ := hb.point (show ((1,0):Plane)≠0 by simp)
  exact ⟨_,hb,hr,_,hq.1,hsub hq.1,(hb.moving hq).resolve_right (hr _ hq)⟩


theorem Block.nocircuit (h:Block f)
    (ha:∀p≠0, vel f p=0 → Node.Focus (jac f p) → Safe f p)
    (he:Safe f 0):¬circuit f:=by
  intro hc
  obtain ⟨N⟩:=network_of_circuit hc
  obtain ⟨q,K,hz,hf,hK,hh⟩:=anchored_network (N.interior h.inf (by rw [h.lead];norm_num)) h.simple h.inf h.rotor.base h.positive
  rcases eq_or_ne q 0 with rfl|hn
  · exact he _ hK hh
  exact ha _ hn hz hf _ hK hh
theorem Block.clean (h:Block f) (ht:tr f 0=0)
    (ha:∀p≠0,vel f p=0 → Node.Focus (jac f p) → Twin.Pair.Absent f p)
    (he:∀K,¬Guard f K):Hopf.Clean f 0:=by
  have hz:Fence.Crowd.Only f 0:=by
    intro p hp
    by_contra hn
    exact (ha p hn hp.zero (by rw [Node.Focus,trace_jac,determinant_jac];exact Fence.Crowd.focal hp)).none hp
  refine ⟨h.rotor.base,h.positive,ht,h.simple,h.inf,
    h.nocircuit (fun p hn hv hf=>(ha p hn hv hf).safe hf) (fun _ hh _=>he _ (hh.guard h.rotor h.positive)),?_,hz.only⟩
  intro z T hu
  exact he _ (periodic_guard h.rotor h.positive hu.projects (hz.around _ hu.projects))
end Lagoon
end Chambers.Sct.Inlet
