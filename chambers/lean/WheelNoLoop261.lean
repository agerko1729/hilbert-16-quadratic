import WheelRobust261
import MarkedUpper261
import NoEscape261

/-! A single occupied source excludes any compact saddle
network around it after a strict positive rotation. Perturb
an intermediate field radially so that motion cannot stop
at a vertex. Forward and backward trapping then force two
orbits about the same equilibrium in a nearby regular field. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine
variable {f g : Coeff} {K H : Set Plane} {p : Plane}

theorem noPair_near (hf : f ∈ U) (hz : vel f 0=0) (h : (sizes f 0).2 ≤ 1) :
    ∀ᶠ F in 𝓝 f, vel F 0=0 → noPair F := by
  have hmark := (Capture.upper f hf).mark hf hz
  have hh := ((continuous_id.prodMk continuous_const : Continuous (fun G : Coeff => (G,(0:Plane)))).tendsto f).eventually hmark
  filter_upwards [hh,open_U.mem_nhds hf] with G hh hg he
  have ht : ((field G).nest 0).encard ≤ 1 := (congrArg Prod.snd (hh he)).trans_le h
  intro x hx y hy
  exact encard_le_one_iff_subsingleton.mp ht
    ⟨Return.orbit_isolated (nonneutral hg) hx.1,(field_eval _ _).trans he,hx.2⟩
    ⟨Return.orbit_isolated (nonneutral hg) hy.1,(field_eval _ _).trans he,hy.2⟩

theorem Turns.conflict (h : Turns f g) (hu : f ∈ U)
    (hd : 0<det f 0) (ht : 0<tr f 0) (hone : (sizes f 0).2 ≤ 1)
    (hf : Guard f H) (he : RegularRim f H) (hg : Guard g K)
    (hp : p ∈ rim K) (hz : vel g p=0) : False := by
  have h₀ : vel f p=0 := h.equilibria.symm.subset hz
  have hn := hg.nonzero hp.1
  obtain ⟨r,hr,hq⟩ := hf.point hn
  have hs : r < 1 := by
    by_contra! hs
    rcases hs.eq_or_lt with e|hs
    · rw [←e,one_smul] at hq
      exact he p hq h₀
    have ha := rim_inner hq ⟨(inv_pos.mpr hr).le,inv_lt_one_of_one_lt₀ hs⟩
    rw [inv_smul_smul₀ hr.ne'] at ha
    exact spin_move (hf.positive ha hn) h₀
  have hnear : ∀ᶠ F in 𝓝 f, (zeros F).Finite ∧ 0<det F 0 ∧ 0<tr F 0 ∧ (vel F 0=0 → noPair F) := by
    have hc : Continuous (fun F => det F 0) := by unfold det;fun_prop
    have htr : Continuous (fun F => tr F 0) := by unfold tr;fun_prop
    filter_upwards [open_U.mem_nhds hu,hc.continuousAt.eventually_const_lt hd,
      htr.continuousAt.eventually_const_lt ht,noPair_near hu hf.base hone] with k hu hd ht he
    exact ⟨Zeros.finite (regular_of_mem hu) (simple_of_mem hu),hd,ht,he⟩
  have hmix : Tendsto (mix f g) (𝓝[>] (0:ℝ)) (𝓝 f) := by
    simpa [mix_zero] using ((mix_cont f g).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,ht,hh⟩ := (eventually_mem_nhdsWithin.and
    (hmix.eventually (eventually_eventually_nhds.mpr hnear))).exists
  change 0<t at ht
  let k := mix f g t
  have hrot := hf.toRotor.mixed hg.toRotor ht.le
  have hv := (h.mid ht).near hf he hrot
  have hb : Tendsto (bias k) (𝓝[>] (0:ℝ)) (𝓝 k) := by
    simpa [bias_zero] using ((bias_cont k).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨d,hd,⟨hfin,hdet,htr,hu⟩,he⟩ := (eventually_mem_nhdsWithin.and (hb.eventually (hh.and hv))).exists
  change 0<d at hd
  have hr' := hrot.biased d
  obtain ⟨he,he'⟩ := he hr'.base
  have hz' : spin (bias k d) p=0 := by rw [bias_spin];simp [k,spin,mix_vel,h₀,hz,wedge]
  have ha := hr'.inner hn hz'.ge ⟨hr,hs⟩
  obtain ⟨I,hI,hI',hi⟩ := hf.pull_orbit hr' he he' htr hdet hfin
  obtain ⟨J,hJ,hJ',hj⟩ := hg.push_orbit hr' hf ((h.last t).exits hg hd) ((h.last t).push hg hd) he hfin
    (rim_inner hp ⟨hr.le,hs⟩) (fun hp => inner_ne hp hq.1) ha
  have heq := hu hr'.base ⟨hI,hi⟩ ⟨hJ,hj⟩
  rw [←heq] at hJ'
  obtain ⟨z,_,_,_,rfl⟩ := hI
  exact hJ' (mem_range_self 0) (hI' (mem_range_self 0))

theorem Turns.no_network (h : Turns f g) (hr : Rotor f) (hu : f ∈ U)
    (ht : 0<tr f 0) (hone : (sizes f 0).2 = 1) (hg : Guard g K) (hs : Separate g K) : False := by
  obtain ⟨p,hp,hz⟩ := hg.knot hs
  have ha := occupied_iff.mpr (hone.trans_ne one_ne_zero)
  have hd : 0<det f 0 := by nlinarith only [(occupied_focus ha).2,sq_nonneg (tr f 0)]
  obtain ⟨G,hG,_,hh⟩ := ha
  exact h.conflict hu hd ht hone.le (periodic_guard hr hd hG.1 hh) (RegularRim.of_orbit hG.1) hg hp hz

end Chambers.Wheel
