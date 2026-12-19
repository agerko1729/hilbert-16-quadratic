import LagoonAccess261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
open Node.Elliptic (Related Trap)
theorem seal_conflict (h : Moored g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    (ha : Advance g k) (hg : Guard k K)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Inside (bias g (2*t)) K) : False := by
  obtain ⟨t,ht,⟨hl,hs,hd,hn⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and ((h.thin hf ho).and hh)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos ht)
  exact hn (ha.conflict_tilt hg ht hH hR hp hp' hv h.rotor ht' hl hs hd)

theorem Moored.monotone (h : Moored g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    (ha : Advance g k) (hk : Landing k) : Moored k := by
  have hl := leading_of_good_infinity h.inf
  refine ⟨hk,?_,h.trap.motion h.rotor hl h.simple h.positive h.trace hk.rotor ha⟩
  intro he
  obtain ⟨K,hK,hs⟩ := hk.toPort.rim he
  apply seal_conflict h hf ho ha hK
  filter_upwards [self_mem_nhdsWithin,(bias_limit g 2).eventually
    ((h.trap.birth h.rotor hl h.simple h.positive).and (nearby hl h.simple h.positive))]
    with t ht hh
  have hz := (h.rotor.biased (2*t)).base
  have ht' : 0<tr (bias g (2*t)) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos (mul_pos two_pos ht))
  obtain ⟨H,hH,hm⟩ := (hh.1 ⟨hz,ht'⟩).self_of_nhds hz
  exact inside hK hs ha h.rotor hh.2.2 hH hm

theorem Moored.clean (h : Moored g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    (ht : tr g 0=0) (hp : Hopf.first g 0<0) : Hopf.Clean g 0 := by
  apply h.toPort.clean ht
  intro K hK
  apply seal_conflict h hf ho ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩ hK
  have hh := weak_birth h.rotor.base ht h.positive (t:=2) (by linarith only [hp])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  have hv := nearby (leading_of_good_infinity h.inf) h.simple h.positive
  filter_upwards [hh,(bias_limit g 2).eventually hv] with t hh hv
  obtain ⟨G,hG,hsub⟩ := hh
  have hb := periodic_guard (h.rotor.biased _) hv.2 hG.1.1.1 hG.1.2.2
  have hr := RegularRim.of_orbit hG.1.1.1
  obtain ⟨r,_,hq⟩ := hb.point (show ((1,0):Plane)≠0 by simp)
  exact ⟨_,hb,hr,_,hq.1,hsub hq.1,(hb.moving hq).resolve_right (hr _ hq)⟩

theorem continue_path (h : Moored g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    {W : Set Coeff} (hw : IsPreconnected W) (hg : g∈W) (hk : k∈W)
    (he : ∀ u∈W, Landing u ∧ Advance g u) : Related f k ∧ Moored k := by
  have hh : ∀ u∈W,Moored u := fun u hu => h.monotone hf ho (he u hu).2 (he u hu).1
  exact ⟨wall hf hw (fun u hu => (hh u hu).localClass) hg hk,hh _ hk⟩


end Lagoon
end Chambers.Sct.Inlet
