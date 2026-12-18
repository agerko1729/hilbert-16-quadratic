import SctPass261

/-! Continuation of a single surrounding orbit along
    a non-strict rotation with persistent equilibria. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Related Trap)
variable {f g k : Coeff} {K : Set Plane}

def Inside (f : Coeff) (K : Set Plane) :=
  ∃ H, Guard f H ∧ RegularRim f H ∧ ∃ p∈H, p∈inner K ∧ 0<spin f p

theorem inside (h : Guard g K) (hs : Separate g K) (ha : Advance f g) {t : ℝ}
    (hr : Rotor f) (hd : 0<det (bias f t) 0)
    {H : Set Plane} (hp : (field (bias f t)).PeriodicOrbit H) (hm : FourCycles.Surrounds H 0) :
    Inside (bias f t) K := by
  have hb := periodic_guard (hr.biased _) hd hp hm
  have he := RegularRim.of_orbit hp
  obtain ⟨p,hp,hz⟩ := h.knot hs
  have hn := h.nonzero hp.1
  have he' : spin (bias f t) p=0 := by rw [bias_spin];simp [spin,ha.zero _ hz,wedge]
  obtain ⟨r,hr,hq⟩ := hb.point hn
  have hv : r<1 := by
    by_contra! hu
    apply (he.strict hb _ hn).ne' he'
    rcases hu.eq_or_lt with e|hu
    · rw [←e,one_smul] at hq;exact Guard.rim_closure hq
    have hh := rim_inner hq ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ hu⟩
    rw [inv_smul_smul₀ hr.ne'] at hh
    exact subset_closure hh
  exact ⟨_,hb,he,_,hq.1,rim_inner hp ⟨hr.le,hv⟩,(hb.moving hq).resolve_right (he _ hq)⟩

theorem seal_conflict (h : Sealed g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    (ha : Advance g k) (hg : Guard k K)
    (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Inside (bias g (2*t)) K) : False := by
  obtain ⟨t,ht,⟨hl,hs,hn⟩,H,hH,hR,p,hp,hp',hv⟩ := (eventually_mem_nhdsWithin.and ((h.thin hf ho).and hh)).exists
  rw [bias_spin] at hv
  have ht' : 0<tr (bias g t) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos ht)
  exact hn (ha.conflict_tilt hg ht hH hR hp hp' hv h.rotor ht' hl hs.simple hs.2.1)

theorem Sealed.monotone (h : Sealed g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    (ha : Advance g k) (hk : Entry k) : Sealed k := by
  have hl := leading_of_good_infinity h.sector.infty.1
  refine ⟨hk,?_,h.trap.motion h.rotor hl h.sole.simple h.sole.2.1 h.trace hk.rotor ha⟩
  intro he
  obtain ⟨K,hK,hs⟩ := hk.sole.network hk.rotor hk.sector.infty.1 (by rw [hk.sector.infty.2.2];norm_num) he
  apply seal_conflict h hf ho ha hK
  filter_upwards [self_mem_nhdsWithin,(bias_limit g 2).eventually
    ((h.trap.birth h.rotor hl h.sole.simple h.sole.2.1).and (nearby hl h.sole.simple h.sole.2.1))]
    with t ht hh
  have hz := (h.rotor.biased (2*t)).base
  have ht' : 0<tr (bias g (2*t)) 0 := by rw [bias_tr];exact add_pos_of_nonneg_of_pos h.trace (mul_pos two_pos (mul_pos two_pos ht))
  obtain ⟨H,hH,hm⟩ := (hh.1 ⟨hz,ht'⟩).self_of_nhds hz
  exact inside hK hs ha h.rotor hh.2.2 hH hm

theorem Entry.clean (h : Entry g) (ht : tr g 0=0) (he : ∀ K, ¬Guard g K) : Hopf.Clean g 0 := by
  refine ⟨h.sole.1,h.sole.2.1,ht,h.sole.simple,h.sector.infty.1,?_,?_,?_⟩
  · intro hc
    obtain ⟨K,hK,_⟩ := h.sole.network h.rotor h.sector.infty.1 (by rw [h.sector.infty.2.2];norm_num) hc
    exact he K hK
  · intro z T hz
    have hG := hz.projects
    exact he _ (periodic_guard h.rotor h.sole.2.1 hG (h.sole.surrounds _ hG))
  intro q hq hd _
  by_contra hn;exact (h.sole.2.2 q hq hn).not_gt hd

theorem Sealed.clean (h : Sealed g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    (ht : tr g 0=0) (hp : Hopf.first g 0<0) : Hopf.Clean g 0 := by
  apply h.toEntry.clean ht
  intro K hK
  apply seal_conflict h hf ho ⟨fun _ => (wedge_fixed _).ge,fun _ h => h⟩ hK
  have hh := weak_birth h.sole.1 ht h.sole.2.1 (t:=2) (by linarith only [hp])
    ((inner_open hK.finiteSize.isClosed).mem_nhds hK.origin)
  have hv := nearby (leading_of_good_infinity h.sector.infty.1) h.sole.simple h.sole.2.1
  filter_upwards [hh,(bias_limit g 2).eventually hv] with t hh hv
  obtain ⟨G,hG,hsub⟩ := hh
  have hb := periodic_guard (h.rotor.biased _) hv.2 hG.1.1.1 hG.1.2.2
  have hr := RegularRim.of_orbit hG.1.1.1
  obtain ⟨r,_,hq⟩ := hb.point (show ((1,0):Plane)≠0 by simp)
  exact ⟨_,hb,hr,_,hq.1,hsub hq.1,(hb.moving hq).resolve_right (hr _ hq)⟩

theorem continue_path (h : Sealed g) (hf : Related f g) (ho : (field f).cycles.encard=1)
    {W : Set Coeff} (hw : IsPreconnected W) (hg : g∈W) (hk : k∈W)
    (he : ∀ u∈W, Entry u ∧ Advance g u) : Related f k ∧ Sealed k := by
  have hh : ∀ u∈W,Sealed u := fun u hu => h.monotone hf ho (he u hu).2 (he u hu).1
  exact ⟨wall hf hw (fun u hu => (hh u hu).localClass) hg hk,hh _ hk⟩

end Chambers.Sct
