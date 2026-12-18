import CrowdUnfed261
import WheelMulti261
import NoEscape261

/-! The inward comparison of WheelCompare261 localized to a
single unoccupied strong source. Other nests need not be empty. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine Lift Limit
variable {f g : Coeff} {K : Set Plane} {z : ℝ → Space}
theorem Guard.has_nest (h : Guard f K) (hf : f∈U) (hd : 0<det f 0) (ht : 0<tr f 0) : occupied f 0 := by
  have hm := (Capture.upper f hf).mark hf h.base
  have hh := ((continuous_id.prodMk continuous_const : Continuous (fun G : Coeff => (G,(0:Plane)))).tendsto f).eventually hm
  have he : ∀ᶠ g in 𝓝 f,0<tr g 0 := by
    have hu : Continuous (fun g : Coeff=>tr g 0) := by unfold tr;fun_prop
    exact hu.continuousAt.eventually_const_lt ht
  have hr := (bias_limit f (-1)).eventually
    (hh.and (he.and ((nearby (regular_of_mem hf) (simple_of_mem hf) hd).and (open_U.mem_nhds hf))))
  simp only [neg_one_mul] at hr
  obtain ⟨d,hp,hm,ht,⟨hu,hd⟩,hr⟩ := (eventually_mem_nhdsWithin.and hr).exists
  obtain ⟨G,hG,_,hs⟩ := h.source_orbit (neg_neg_of_pos hp) ht hd hu
  have hz := (h.toRotor.biased (-d)).base
  have he : occupied (bias f (-d)) 0 := ⟨G,Return.orbit_isolated (nonneutral hr) hG,(field_eval _ _).trans hz,hs⟩
  simp only [id_eq] at hm
  rw [occupied_iff,hm hz] at he
  exact occupied_iff.mpr he

theorem Winding.rests (h : Winding f z) (hf : f ∈ U) (hn : ¬occupied f 0) (hd : 0<det f 0) (ht : 0<tr f 0) :
    ∃ p ∈ shadow z, vel f p = 0 ∧ Tendsto (affine ∘ z) atTop (𝓝 p) := by
  have hfin := Zeros.finite (regular_of_mem hf) (simple_of_mem hf)
  have hs : shadow z ⊆ zeros f := by
    intro p hp
    by_contra he
    exact hn ((h.guard hfin hp he).has_nest hf hd ht)
  have hω : omega z ⊆ up '' zeros f := by
    intro q hq
    exact ⟨_,hs ⟨_,hq,rfl⟩,up_affine (in_disk h.track.solution hq) (h.inside _ hq)⟩
  obtain ⟨q,hq,hm,ht⟩ := end_eq h.track.solution
    (finite_collapse h.track.solution ((hfin.image up).subset hω))
  have hq' : q ∈ omega z := ht.mapClusterPt
  have hp : affine q ∈ shadow z := ⟨q,hq',rfl⟩
  exact ⟨_,hp,hs hp,(chart_cont (h.inside _ hq')).tendsto.comp ht⟩

theorem Guard.blocked (h : Guard g K) (hf : Rotor f) (hu : f ∈ U) (hn : ¬occupied f 0)
    (hd : 0 < det f 0) (ht : 0 < tr f 0) (hin : Inward f g)
    (he : zeros g = zeros f) (hsad : ∀ p ∈ rim K, vel g p = 0 → det g p < 0) : False := by
  obtain ⟨z,hz,hsub,hpath⟩ := h.winds hf ⟨hf.base,hd,ht⟩ hin he.subset
  obtain ⟨p,hp,hv,hlim⟩ := hz.rests hu hn hd ht
  have hp' : p ≠ 0 := fun he => hz.outside (he ▸ hp)
  have hv' : vel g p = 0 := he.symm.subset hv
  have hr := (h.closure_cases (hsub hp)).resolve_left fun hi => spin_move (h.positive hi hp') hv'
  let B : Face := ⟨p,hp'⟩
  have hfin : (zeros g).Finite := by rw [he]; exact Zeros.finite (regular_of_mem hu) (simple_of_mem hu)
  exact B.no_saddle_end h hf hin hfin hv' (hsad p hr hv') hr hz.track hz.height hpath hlim

end Chambers.Wheel
