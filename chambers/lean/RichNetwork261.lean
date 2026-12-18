import RichReturn261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich.Axis.Point
open Chambers.Affine Network
variable (q:Point)
theorem no_circuit (hi:¬badInfinity q.f) (hs:SimpleZeros q.f) (hl:leadingTag q.f=0) : ¬circuit q.f := by
  intro hh
  obtain ⟨N⟩:=network_of_circuit hh
  have hN:=N.interior hi (by omega)
  have C:=N.chart hN
  have hu (p:Space) (hp:p∈N.knots) : (affine p).2=0 :=
    (q.on_axis (C.knot p hp).1).mp (C.knot p hp).2
  have he (p:Space) (hp:p∈N.support) : (affine p).2=0 := by
    rcases hp with hp|⟨i,j,z,e,t,rfl⟩
    · exact hu p hp
    by_contra hv
    have hm:Move q (affine ∘ z) (fun t=>(z t).2):=
      ⟨fun x=>C.ode _ _ _ e x,e.orbit.cont.snd,fun x=>hN _ (N.track_mem e x),fun x=>C.move _ _ _ e x⟩
    exact (hm.improves (t:=t) hv).connect (hu i e.left) (hu j e.right)
      ((C.cont i (N.knot_mem e.left)).tendsto.comp e.start) ((C.cont j (N.knot_mem e.right)).tendsto.comp e.stop)
  obtain ⟨p,hp,hd,hp'⟩:=N.uncut_mark hi hs
  obtain ⟨v,hv,hw⟩:=(N.uncut_iff p).mp hp' (1,0)
  rw [finite_line p (1,0) (hN _ hv).ne'] at hw
  have hk:=(mul_eq_zero.mp hw).resolve_left (hN _ hv).ne'
  simp [wedge,he v hv] at hk
  exact ((q.on_axis hp).mpr hk).not_ge hd.le
end Chambers.Sct.Rich.Axis.Point