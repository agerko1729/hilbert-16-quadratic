import SkiesEchoProject261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
open Sct (reverse)
variable {p C D R ρ s z u:ℝ} {x:Box} {q:Plane} {G K:Set Plane} {f j:Coeff} {w:Data}
theorem push_back (h:Screen (core w) j K) (hr:w.Roots) (ht:Turns w) (hs:0<tr w.f w.q):
    ∃G,(field w.f).PeriodicOrbit G:=by
  have ha:¬badInfinity (core w):=mt (move hr).inverse.infinity hr.chart.infty.1
  have hf:=Zeros.finite (leading_of_good_infinity ha) (simple_push (move hr) hr.regular_roots)
  obtain ⟨G,hG,_⟩:=h.runs (core_rotor hr ht) ((track hr).2.symm ▸ hr.marked.2.1.2) ((track hr).1.symm ▸ hs) hf
  exact ⟨_,(move hr).inverse.conjugacy.periodic hG⟩
theorem ellpos (hc:0<C) (hx:Base p x) (ht:0<L p x):0<ell (data p C x):=by
  rw [coeff (hx.roots hc),hx.idL hc]
  exact mul_pos (mul_pos hc (span_pos (hx.roots hc))) ht
theorem firstpos (hc:0<C) (hx:Base p x) (ht:0<L p x):0<Hopf.first (data p C x).f (mark C):=by
  obtain ⟨u,hu,he⟩:=first_mul (hx.roots hc) (hx.weak hc)
  rw [Data.zenith] at he
  exact he.symm ▸ mul_pos hu (ellpos hc hx ht)
theorem no_detune (hc:0<C) (hx:Base p x) (ht:0<L p x) (ha:Clear p C x):
    ∀ᶠs in 𝓝[>] (0:ℝ),Turns (F p C x s) ∧ 0<tr (F p C x s).f (F p C x s).q ∧ Void (F p C x s):=by
  have hk:=firstpos hc hx ht
  have hv:=ha.near (Hopf.cubic ha.zero ha.trace ha.positive hk.ne')
  have he:Continuous (fun s=>(F p C x s).f):=(field_ct p C).comp (f:=fun s=>(x,s)) (continuous_const.prodMk continuous_id)
  have hu:Tendsto (fun s=>((F p C x s).f,mark C)) (𝓝 0) (𝓝 ((data p C x).f,mark C)):=by
    simpa only [zeroF hc hx] using (he.prodMk (continuous_const (y:=mark C))).tendsto 0
  have hy:∀ᶠs in 𝓝 (0:ℝ),Turns (F p C x s):=by
    apply Jet.Patch.turns_near he.continuousAt (by simp only [at_mark];fun_prop)
    rw [zeroF hc hx];exact weak_turn (hx.roots hc) (hx.weak hc)
  filter_upwards [(hu.eventually hv).filter_mono nhdsWithin_le_nhds,hy.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s hs hv hh
  have ht:0<tr (F p C x s).f (F p C x s).q:=at_pos (hx.roots hc) (mul_pos (sq_pos_of_pos hc) hh)
  refine ⟨hv,ht,?_⟩
  have hm:vel (F p C x s).f (mark C)=0:=by rw [←at_mark p C x s];exact (hx.ready hc s).zn.2.1
  rw [at_mark] at ht
  have he:=(hs hm).1 (mul_pos ht hk)
  intro G hG
  have hi:=Return.orbit_isolated (nonneutral he.1) hG
  rw [he.2] at hi;exact hi
end Chambers.Skies.Median.Coast.Wave.Echo