import WheelBias261
import NodeTable261
import WheelPlace261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Limit Chambers.Lift
variable {f g : Coeff} {z : ℝ → Space} {S : Set Plane}

/-- A compact region supporting regular fixed-orientation motion. -/
structure Box (f : Coeff) (S : Set Plane) : Prop extends Rotor f where
  size : IsCompact S
  moving : ∀ x ∈ S, vel f x ≠ 0
  rate : ∀ x ∈ S, 0 ≤ spin f x

theorem omega_box (hS : IsCompact S) (hz : Trajectory g z) (hw : 0 < (z 0).2)
    (hs : ∀ᶠ t in atTop, affine (z t) ∈ S) : omega z ⊆ up '' S := by
  apply omega_sub (hS.image continuous_up).isClosed
  filter_upwards [hs] with t ht
  exact ⟨_,ht,up_affine (hz.mem t) (hz.height_pos hw t)⟩

theorem Box.forward (h : Box f S) (hf : (zeros f).Finite)
    (hz : Trajectory f z) (hw : 0 < (z 0).2) (hs : ∀ᶠ t in atTop, affine (z t) ∈ S) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ S := by
  have ht := omega_box h.size hz hw hs
  have hi : shadow z ⊆ S := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨x,hx,rfl⟩ := ht hq
    simpa using hx
  have hg : Winding f z := ⟨h.toRotor,hz,hw,by
    intro q hq; obtain ⟨x,_,rfl⟩ := ht hq; exact up_pos x,
    fun he => h.moving 0 (hi he) h.base,fun _ hx => h.rate _ (hi hx)⟩
  obtain ⟨G,hp,hG⟩ := hg.loop hf fun _ hx => h.moving _ (hi hx)
  exact ⟨G,hp,hG.trans hi⟩

theorem Box.backward (h : Box f S) (hf : (zeros f).Finite)
    (hz : Trajectory f z) (hw : 0 < (z 0).2) (hs : ∀ t ≤ 0, affine (z t) ∈ S) :
    ∃ G, (field f).PeriodicOrbit G ∧ G ⊆ S := by
  have hy := reverseTrack hz
  have ht := omega_box h.size hy (by simpa using hw)
    ((eventually_ge_atTop 0).mono fun t h => hs (-t) (neg_nonpos.mpr h))
  have he : ∃ᶠ t : ℝ in atTop, z (-t) ∈ disk := (Eventually.of_forall hy.mem).frequently
  obtain ⟨q,_,hq⟩ := disk_compact.exists_mapClusterPt_of_frequently he
  obtain ⟨x,hx,heq,hh⟩ := travels hy.solution hq
  have hu (t : ℝ) : 0 < (x t).2 ∧ affine (x t) ∈ S := by
    obtain ⟨u,hu,he⟩ := ht (hh t)
    rw [←he,affine_up]
    exact ⟨up_pos _,hu⟩
  have hn : compact (-f) (x 0) ≠ 0 := by
    intro he
    have ha := (finite_zero (hu 0).1.ne' he).2
    apply h.moving _ (hu 0).2
    simpa [Node.neg_vel] using ha
  have hg := reverseTrack (hx.trajectory hn)
  rw [neg_neg] at hg
  exact h.forward hf hg (by simpa using (hu 0).1) (Eventually.of_forall fun t => (hu (-t)).2)

end Chambers.Wheel
