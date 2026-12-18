import HoldRadial261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine Wheel
variable {f g:Coeff} {K G:Set Plane} {p:Plane}
theorem reverse_zero (f:Coeff) (p:Plane): vel (reverse f) (flipY p)=0 ↔ vel f p=0:=by
  unfold reverse vel
  rw [reflect_hom,show hom (-f) p 1= -hom f p 1 from Node.neg_vel _ _]
  constructor
  · intro h
    have hh:=congrArg flipY h
    rwa [flipY_twice,flipY_zero,neg_eq_zero] at hh
  · intro h;rw [h,neg_zero,flipY_zero]
theorem reverse_base (f:Coeff) : vel (reverse f) 0=0 ↔ vel f 0=0:= by
  simpa only [flipY_zero] using reverse_zero f 0
theorem reverse_area (f:Coeff) (p:Plane) : det (reverse f) (flipY p)=det f p := by
  rw [reverse,reflect_det,Node.neg_det]
theorem reverse_mark (f:Coeff) (p:Plane) : tr (reverse f) (flipY p)= -tr f p:= by
  rw [reverse,reflect_tr,Node.neg_tr]
theorem flip_orbit (h:(field f).PeriodicOrbit G) (hx:FourCycles.Surrounds G p):
    (field (reverse f)).PeriodicOrbit (flipY '' G) ∧ FourCycles.Surrounds (flipY '' G) (flipY p) := by
  have h₁: (field (-f)).PeriodicOrbit G := by
    have he:=(clockChange f (-1) (by norm_num)).periodic h
    change (field ((-1:ℝ) • f)).PeriodicOrbit (id '' G) at he
    rwa [neg_one_smul,image_id] at he
  let u:=(mirror_push (-f)).conjugacy
  have he : ⇑u.map=flipY := by
    funext a
    change act mirror2 a+0=flipY a
    ext <;> simp [act,mirror2,flipY]
  have hh:=u.periodic h₁
  have hk:=FourCycles.Conjugacy.surrounds_map u.map hx
  rw [he] at hh hk
  exact ⟨hh,hk⟩
theorem press {L:Deform} (h:Guard g K) (hr:Rotor f) (hs:SimpleZeros f) (hi:¬badInfinity f)
    (hd:0<det f 0) (he:∀ᶠ k in 𝓝 f,L.exits k g K) (hp:L.pushes f K) : Pressed (reverse f) := by
  let B:=flipY '' L.disk K
  have hu:Continuous flipY:=by unfold flipY;fun_prop
  have hb:IsCompact B:=(L.proper _ h.compact_inner).image hu
  have hz:∀p∈B,vel (reverse f) p=0 → p=0:=by
    rintro _ ⟨p,hp',rfl⟩ he
    rw [hp.sole hp' ((reverse_zero f _).mp he),flipY_zero]
  have hu:∀ᶠ k in 𝓝 f,vel k 0=0 → tr k 0<0 →
      ∃G,(field k).PeriodicOrbit G ∧ G⊆L.disk K ∧ FourCycles.Surrounds G 0:=by
    filter_upwards [he,hp.near h hr,hr.near,Wheel.nearby (leading_of_good_infinity hi) hs hd] with k he hp hr hh hk ht
    exact Deform.reverse_trap h (hr hk) he (hp hk) hh.1 hh.2 ht
  have hh:Tendsto reverse (𝓝 (reverse f)) (𝓝 f):=by
    simpa only [reverse_twice] using reverse_cont.tendsto (reverse f)
  have hc:∀ᶠ k in 𝓝 (reverse f),k∈Hopf.plus → ∃G,(field k).PeriodicOrbit G ∧ G⊆B ∧ FourCycles.Surrounds G 0:=by
    filter_upwards [hh.eventually hu] with k hk ht
    obtain ⟨G,hG,hb,ha⟩:=hk ((reverse_base _).mpr ht.1) (by rw [reverse_tr];exact neg_neg_of_pos ht.2)
    obtain ⟨hj,hx⟩:=flip_orbit hG ha
    rw [reverse_twice] at hj
    rw [flipY_zero] at hx
    exact ⟨_,hj,image_mono hb,hx⟩
  constructor
  · refine ⟨B,hb,hz,?_⟩
    filter_upwards [hc] with k hk ht
    obtain ⟨G,hG,hb,_⟩:=hk ht
    exact ⟨G,hG,hb⟩
  filter_upwards [hc] with k hk ht
  obtain ⟨G,hG,_,ha⟩:=hk ht
  exact ⟨G,hG,ha⟩
end Chambers.Sct.Hold