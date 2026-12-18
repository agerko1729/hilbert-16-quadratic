import CrowdCorridor261

/-! Pull a transformed comparison back to the
centred radial coordinates of the original nest. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
variable {w u : Binest.Data}

def center (w : Binest.Data) := change Id2 (-w.a) (C w)
theorem cent (w : Binest.Data) : Pushes Id2 (-w.a) (C w) (center w) :=
  change_spec _ _ _ (by norm_num [determinant,Id2,wedge])
theorem back (w : Binest.Data) : Pushes Id2 w.a (center w) (C w) := by
  apply Binest.push_vel (by norm_num [Id2,determinant,wedge])
  intro z;simpa [act_id] using ((cent w).forward (z+w.a)).symm
theorem vel_center (w : Binest.Data) (p : Plane) : vel (center w) p=vel (C w) (p+w.a) := by
  simpa only [act_id] using ((back w).forward p).symm
theorem Roots.rotor (h : Roots w) (hf : Node.Focus (jac (C w) w.a)) : Rotor (center w) := by
  apply rotor_push (h.poles w.right).1 hf (cent w) (by rw [act_id,add_neg_cancel])
  rw [←C,initial_rate]
  simpa [determinant,wedge,Id2] using h.sides.1

def centered (w : Binest.Data) := {p : Plane | p+w.a∈J w}
structure Channel (w : Binest.Data) where
  send : Plane→Plane
  back : Plane→Plane
  fw : MapsTo send (J w) (J w)
  bw : MapsTo back (J w) (J w)
  left : ∀p∈J w,back (send p)=p
  right : ∀p∈J w,send (back p)=p
  forward : ContinuousOn send (J w)
  backward : ContinuousOn back (J w)
  base : send w.a=w.a

def Channel.slab (P : Channel w) : Slab (centered w) where
  send := fun p=>P.send (p+w.a)-w.a
  back := fun p=>P.back (p+w.a)-w.a
  openJ := (corridor_open w).preimage (continuous_id.add continuous_const)
  fw := by intro p hp;change _-w.a+w.a∈J w;rw [sub_add_cancel];exact P.fw hp
  bw := by intro p hp;change _-w.a+w.a∈J w;rw [sub_add_cancel];exact P.bw hp
  left := by intro p hp;rw [sub_add_cancel,P.left _ hp,add_sub_cancel_right]
  right := by intro p hp;rw [sub_add_cancel,P.right _ hp,add_sub_cancel_right]
  forward := (P.forward.comp (continuous_id.add continuous_const).continuousOn (fun _ hp=>hp)).sub continuousOn_const
  backward := (P.backward.comp (continuous_id.add continuous_const).continuousOn (fun _ hp=>hp)).sub continuousOn_const
  base := by simp [P.base]

def Channel.permits (P : Channel w) (u : Binest.Data) (K : Set Plane) :=
  ∀ (x : ℝ→Plane) (v : ℝ→ℝ),Continuous v → (∀t,0<v t) → (∀t,HasDerivAt x (v t • vel (C u) (x t)) t) →
    ∃r : ℝ→Plane,∀t,x t∈J w → P.back (x t)∈Binest.Disk w.a K → HasDerivAt (P.back ∘ x) (r t) t ∧
      ContinuousAt r t ∧ 0≤wedge (vel (C w) (P.back (x t))) (r t)

theorem Channel.pull (P : Channel w) {K G : Set Plane} (ha : u.a=w.a)
    (he : ∀p∈closure (inner G),p+w.a∈Binest.Disk w.a K)
    (hk : closure (inner G)⊆centered w) (hp : P.permits u K) :
    RegularPull P.slab (center w) (center u) G := by
  intro x v hv hx hd
  let y := fun t => x t+w.a
  have hder (t : ℝ) : HasDerivAt y (v t • vel (C u) (y t)) t := by
    have hh := (hd t).add_const w.a
    rwa [vel_center,ha] at hh
  obtain ⟨r,hr⟩ := hp y v hv hx hder
  refine ⟨r,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := P.slab.pull hk ht
  have ht' := he _ h₂
  change P.back (y t)-w.a+w.a∈Binest.Disk w.a K at ht'
  rw [sub_add_cancel] at ht'
  obtain ⟨hb,hc,hh⟩ := hr t h₁ ht'
  refine ⟨hb.sub_const w.a,hc,?_⟩
  rw [vel_center,show P.slab.back (x t)=P.back (y t)-w.a from rfl,sub_add_cancel]
  exact hh

theorem Roots.transfer (h : Roots w) (hu : Roots u) (ho : Oval (u.chart u.right))
    (ha : u.a=w.a) (hx : u.X=w.X) (ht : 0<tr (C u) u.a) (hf : Node.Focus (jac (C u) u.a))
    {K : Set Plane} (hk : Binest.Circle (C w) w.a K) (P : Channel w) (hp : P.permits u K) :
    Tests.Present (field (C u)) u.a := by
  let G := place Id2 (-w.a) '' K
  have hc := hk.push (cent w)
  rw [act_id,add_neg_cancel] at hc
  have hm (s : Binest.Data) := (back s).eigenvalues 0
  simp only [act_zero,zero_add] at hm
  have hd : 0<det (center w) 0 := by rw [←(hm w).2];exact (h.signs _).1
  have hd' : 0<det (center u) 0 := by rw [←(hm u).2];exact (hu.signs _).1
  have hg : Guard (center w) G := periodic_guard (h.rotor hk.focus) hd hc.orbit hc.around
  have hs (p : Plane) (hp : p∈closure (inner G)) : p+w.a∈Binest.Disk w.a K := by
    apply Binest.disk_push (cent w)
    rw [act_id,act_id,add_neg_cancel_right,add_neg_cancel]
    exact Binest.on_disk hg hp
  have hJ : closure (inner G)⊆centered w := fun p hp=>h.slab_disk hk (hs p hp)
  have hj : J u=J w := by simp [J,hx]
  have he (p : Plane) (hv : p∈centered w) (hn : p≠0) (hs : spin (center u) p≤0) :
      p.2<0 ∧ (vel (center u) p).2≠0 := by
    rw [spin,vel_center] at hs
    have hb := hu.test ho hf (p:=p+u.a) (by rw [ha,hj];exact hv) (by simp [hn])
      (by rwa [add_sub_cancel_right])
    rw [vel_center];exact ⟨by simpa using hb.1,hb.2⟩
  have hfin := Zeros.finite (leading_of_good_infinity (mt (cent u).inverse.infinity ho.infinity))
    (simple_push (cent u) (hu.simple _))
  obtain ⟨L,hL,hl⟩ := P.slab.forces hg (fun p hp=>hc.moving hp.1) hJ (hu.rotor hf) hfin hd'
    ((hm u).1 ▸ ht) (P.pull ha hs hJ hp) he
  obtain ⟨p,⟨hz,hf'⟩,he',_⟩ := FourCycles.periodic_orbit_mark hL
  have H' : Binest.Circle (center u) p L := ⟨hL,he',(field_eval _ _).symm.trans hz⟩
  have H := H'.push (back u)
  rw [act_id] at H
  have hv : 0<(p+u.a).2 := by
    obtain ⟨z,hz,hn,⟨T,hT,ht⟩,he⟩ := hL
    let B : FourCycles.Loop (field (center u)) := ⟨z,hz,hn,T,hT,ht⟩
    obtain ⟨t,ht⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show FourCycles.Surrounds (range B.z) p from he.symm ▸ he')).1
    rw [FourCycles.Perko.Chart.height,FourCycles.Perko.Chart.height] at ht
    have hh := h.high (hl (he ▸ mem_range_self t))
    change (z t).2 < p.2 at ht
    rw [ha];simp only [Prod.snd_add] at hh ⊢;linarith only [hh,ht]
  have ht' := hu.top_eq ho ⟨H.zero,focus_index H.focus,.inr ⟨_,H.orbit,H.around⟩⟩ hv
  rw [ht'] at H
  exact .inr ⟨_,H.orbit,H.around⟩
end Chambers.Fence.Crowd
