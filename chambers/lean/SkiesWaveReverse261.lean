import SkiesWaveCanvas261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave
open Chambers.Affine Trine Wheel
open Sct (reverse)
variable {p C D R ρ s z u:ℝ} {x:Box} {q:Plane} {G K:Set Plane} {f j:Coeff} {w:Data}
theorem flip_rotor (hr:Rotor f):Rotor (reverse f):=by
  refine ⟨(Sct.Hold.reverse_base _).mpr hr.base,?_⟩
  intro p hp
  have he:initial (reverse f) p=initial f (flipY p):=by simp [initial,reverse,reflect,jac,wedge,act,flipY];ring
  rw [he];exact hr.rot _ (fun e=>hp (by rw [←flipY_twice p,e,flipY_zero]))
theorem flip_fin (hr:(zeros f).Finite):(zeros (reverse f)).Finite:=by
  apply (hr.image flipY).subset
  intro p hp
  refine ⟨flipY p,(Sct.Hold.reverse_zero _ _).mp ?_,flipY_twice _⟩
  rwa [flipY_twice]
theorem Screen.lifts (h:Screen (reverse (core w)) j K) (hr:w.Roots) (ht:Turns w) (hs:tr w.f w.q<0):
    ∃G,(field w.f).PeriodicOrbit G:=by
  have he:=Sct.Hold.reverse_area (core w) 0
  have hh:=Sct.Hold.reverse_mark (core w) 0
  rw [flipY_zero,(track hr).2] at he
  rw [flipY_zero,(track hr).1] at hh
  have ha:¬badInfinity (core w):=mt (move hr).inverse.infinity hr.chart.infty.1
  have hf:=Zeros.finite (leading_of_good_infinity ha) (simple_push (move hr) hr.regular_roots)
  obtain ⟨G,hG,_⟩:=h.runs (flip_rotor (core_rotor hr ht)) (he.symm ▸ hr.marked.2.1.2) (hh.symm ▸ neg_pos.mpr hs) (flip_fin hf)
  have h₁:∃K,(field (-core w)).PeriodicOrbit K:=⟨_,(mirror_push (-core w)).inverse.conjugacy.periodic hG⟩
  obtain ⟨H,hH⟩:=h₁
  have hc:=(clockChange (-core w) (-1) (by norm_num)).periodic hH
  change (field ((-1:ℝ) • (-core w))).PeriodicOrbit (id '' H) at hc
  rw [neg_one_smul,neg_neg,image_id] at hc
  exact ⟨_,(move hr).inverse.conjugacy.periodic hc⟩
def Clear (p C:ℝ) (x:Box):=Hopf.Clean (data p C x).f (mark C)
theorem ellneg (hc:0<C) (hx:Base p x) (ht:L p x<0):ell (data p C x)<0:=by
  rw [coeff (hx.roots hc),hx.idL hc]
  exact mul_neg_of_pos_of_neg (mul_pos hc (span_pos (hx.roots hc))) ht
theorem firstneg (hc:0<C) (hx:Base p x) (ht:L p x<0):Hopf.first (data p C x).f (mark C)<0:=by
  obtain ⟨u,hu,he⟩:=first_mul (hx.roots hc) (hx.weak hc)
  rw [Data.zenith] at he
  exact he.symm ▸ mul_neg_of_pos_of_neg hu (ellneg hc hx ht)
theorem no_detune (hc:0<C) (hx:Base p x) (ht:L p x<0) (ha:Clear p C x):
    ∀ᶠs in 𝓝[<] (0:ℝ),Turns (F p C x s) ∧ tr (F p C x s).f (F p C x s).q<0 ∧ Void (F p C x s):=by
  have hk:=firstneg hc hx ht
  have hv:=ha.near (Hopf.cubic ha.zero ha.trace ha.positive hk.ne)
  have he:Continuous (fun s=>(F p C x s).f):=(field_ct p C).comp (f:=fun s=>(x,s)) (continuous_const.prodMk continuous_id)
  have hu:Tendsto (fun s=>((F p C x s).f,mark C)) (𝓝 0) (𝓝 ((data p C x).f,mark C)):=by
    simpa only [zeroF hc hx] using (he.prodMk (continuous_const (y:=mark C))).tendsto 0
  have hy:∀ᶠs in 𝓝 (0:ℝ),Turns (F p C x s):=by
    apply Jet.Patch.turns_near he.continuousAt (by simp only [at_mark];fun_prop)
    rw [zeroF hc hx];exact weak_turn (hx.roots hc) (hx.weak hc)
  filter_upwards [(hu.eventually hv).filter_mono nhdsWithin_le_nhds,hy.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s hs hv hh
  have ht:tr (F p C x s).f (F p C x s).q<0:=at_neg (hx.roots hc) (mul_neg_of_pos_of_neg (sq_pos_of_pos hc) hh)
  refine ⟨hv,ht,?_⟩
  have hm:vel (F p C x s).f (mark C)=0:=by rw [←at_mark p C x s];exact (hx.ready hc s).zn.2.1
  rw [at_mark] at ht
  have he:=(hs hm).1 (mul_pos_of_neg_of_neg ht hk)
  intro G hG
  have hi:=Return.orbit_isolated (nonneutral he.1) hG
  rw [he.2] at hi;exact hi
end Chambers.Skies.Median.Coast.Wave