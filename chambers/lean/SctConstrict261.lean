import SctBack261

/-! One-orbit contraction to zero trace throughout the
    open exclusion domain, including vanishing mixed
    terms and exceptional oblique directions. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Constrict
open Wheel Chambers.Affine
open Node.Elliptic (Related Trap Sole)
variable {f g k : Coeff} {K : Set Plane}

structure Route (g : Coeff) : Prop where
  sole : Sole g
  rotor : Rotor g
  trace : 0≤tr g 0
  inf : ¬badInfinity g
  leading : leadingTag g=0
  excluded : Excludes g

structure Stored (g : Coeff) : Prop extends Route g where
  safe : ¬circuit g
  trap : Trap g

theorem Stored.localClass (h : Stored g) : Sct.localClass g :=
  h.excluded.localClass h.sole h.inf h.safe h.trace

theorem collision (h : Stored g)
    (ha : Advance g k) (hg : Guard k K)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Inside (bias g (2*t)) K) : False := by
  obtain ⟨t,ht,⟨hl,hs,hn⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and ((h.excluded.thin h.sole h.inf h.trace).and hh)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos ht)
  exact hn (ha.conflict_tilt hg ht hH hR hp hp' hv h.rotor ht' hl hs.simple hs.2.1)

theorem Stored.monotone (h : Stored g)
    (ha : Advance g k) (hk : Route k) : Stored k := by
  have hl := leading_of_good_infinity h.inf
  refine ⟨hk,?_,h.trap.motion h.rotor hl h.sole.simple h.sole.2.1 h.trace hk.rotor ha⟩
  intro he
  obtain ⟨K,hK,hs⟩ := hk.sole.network hk.rotor hk.inf (by rw [hk.leading];norm_num) he
  apply collision h ha hK
  filter_upwards [self_mem_nhdsWithin,(bias_limit g 2).eventually
    ((h.trap.birth h.rotor hl h.sole.simple h.sole.2.1).and (nearby hl h.sole.simple h.sole.2.1))]
    with t ht hh
  have hz := (h.rotor.biased (2*t)).base
  have ht' : 0<tr (bias g (2*t)) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos (mul_pos two_pos ht))
  obtain ⟨H,hH,hm⟩ := (hh.1 ⟨hz,ht'⟩).self_of_nhds hz
  exact inside hK hs ha h.rotor hh.2.2 hH hm

theorem Route.clean (h : Route g) (ht : tr g 0=0) (he : ∀ K, ¬Guard g K) : Hopf.Clean g 0 := by
  refine ⟨h.sole.1,h.sole.2.1,ht,h.sole.simple,h.inf,?_,?_,?_⟩
  · intro hc
    obtain ⟨K,hK,_⟩ := h.sole.network h.rotor h.inf (by rw [h.leading];norm_num) hc
    exact he K hK
  · intro z T hz
    have hG := hz.projects
    exact he _ (periodic_guard h.rotor h.sole.2.1 hG (h.sole.surrounds _ hG))
  intro q hq hd _
  by_contra hn;exact (h.sole.2.2 q hq hn).not_gt hd

theorem Stored.clean (h : Stored g)
    (ht : tr g 0=0) (hp : Hopf.first g 0<0) : Hopf.Clean g 0 := by
  apply h.toRoute.clean ht
  intro K hK
  apply collision h ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩ hK
  have hh := weak_birth h.sole.1 ht h.sole.2.1 (t:=2) (by linarith only [hp])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  have hv := nearby (leading_of_good_infinity h.inf) h.sole.simple h.sole.2.1
  filter_upwards [hh,(bias_limit g 2).eventually hv] with t hh hv
  obtain ⟨G,hG,hsub⟩ := hh
  have hb := periodic_guard (h.rotor.biased _) hv.2 hG.1.1.1 hG.1.2.2
  have hr := RegularRim.of_orbit hG.1.1.1
  obtain ⟨r,_,hq⟩ := hb.point (show ((1,0):Plane)≠0 by simp)
  exact ⟨_,hb,hr,_,hq.1,hsub hq.1,(hb.moving hq).resolve_right (hr _ hq)⟩

theorem continue_path (h : Stored g) (hf : Related f g)
    {W : Set Coeff} (hw : IsPreconnected W) (hg : g∈W) (hk : k∈W)
    (he : ∀ u∈W, Route u ∧ Advance g u) : Related f k ∧ Stored k := by
  have hh : ∀ u∈W,Stored u := fun u hu => h.monotone (he u hu).2 (he u hu).1
  exact ⟨wall hf hw (fun u hu => (hh u hu).localClass) hg hk,hh _ hk⟩

end Chambers.Sct.Constrict
