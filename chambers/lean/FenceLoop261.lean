import FenceSpin261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine Chambers.Wheel Lift Limit
open Chambers.Single (Y above_iff)
variable {r : Data} {m : Plane} {f : Coeff}

theorem Base.loop (h : Base r m f) (hf : (zeros f).Finite) :
    ∃ G : Set Plane, (field f).PeriodicOrbit G ∧ ∀ v ∈ G, 0 ≤ m.2+v.2 := by
  obtain ⟨z,hz,hw,hy,hv,ha⟩ := h.launch
  have hs := h.toView.stays hz hw hy hv
  obtain ⟨b,hb,hE⟩ := energy_floor h.source hz hw
  let S := {q : Plane | 0 ≤ m.2+q.2} ∩ {q | 0 ≤ spin f q} ∩ {q | b ≤ Collar.energy f 0 q}
  have hc : Continuous (Collar.energy f 0) := by
    unfold Collar.energy Collar.metric Collar.dot act; fun_prop
  have hS : IsClosed S := ((isClosed_le continuous_const (continuous_const.add continuous_snd)).inter
    (isClosed_le continuous_const (spin_cont f))).inter (isClosed_le continuous_const hc)
  have he' : shadow z ⊆ S := by
    apply shadow_sub hS _ hs
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨⟨((above_iff (hz.height_pos hw t)).mp (h.toView.upper hz hw hy t ht)).le,
      (h.rotates hz hw hy hv ha t ht).le⟩,hE t ht⟩
  have h₀ : (0:Plane) ∉ shadow z := by
    intro he
    have ht : b ≤ Collar.energy f 0 0 := (he' he).2
    simp [Collar.energy,Collar.metric,Collar.dot,act_zero] at ht
    exact hb.not_ge ht
  have hwind : Winding f z := ⟨h.rotor,hz,hw,hs,h₀,fun _ h => (he' h).1.2⟩
  have hn (q) (hq : q ∈ shadow z) (hq' : vel f q = 0) : False := by
    have hh := h.model.sole (m+q) (he' hq).1.1 ((h.speed q).symm.trans hq')
    have he : q = 0 := add_left_cancel (show m+q=m+0 by simpa using hh)
    exact h₀ (he ▸ hq)
  obtain ⟨G,hg,hg'⟩ := hwind.loop hf hn
  exact ⟨G,hg,fun _ hh => (he' (hg' hh)).1.1⟩

theorem Model.loop (H : Model r m) (he : (zeros r.p.make).Finite) :
    ∃ G : Set Plane, (field r.p.make).PeriodicOrbit G ∧ ∀ v ∈ G, 0 ≤ v.2 := by
  let f := change Id2 (-m) r.p.make
  have h : Base r m f := ⟨⟨H.toReady,change_spec _ _ _ id_pos.ne'⟩,H⟩
  have hf : (zeros f).Finite := by
    apply (he.image (fun v => v-m)).subset
    intro v hv
    exact ⟨m+v,(h.speed v).symm.trans hv,by dsimp; abel⟩
  obtain ⟨G,⟨z,hz,⟨u,v,hu⟩,⟨T,hT,hp⟩,rfl⟩,hv⟩ := h.loop hf
  let y := fun t => m+z t
  refine ⟨range y,⟨y,?_,⟨u,v,by simpa [y] using hu⟩,⟨T,hT,fun t => congrArg (fun v => m+v) (hp t)⟩,rfl⟩,?_⟩
  · intro t
    have hh := (hz t).const_add m
    rw [field_eval,h.speed] at hh
    rw [field_eval]
    exact hh
  rintro _ ⟨t,rfl⟩
  exact hv _ (mem_range_self t)

end Chambers.Fence
