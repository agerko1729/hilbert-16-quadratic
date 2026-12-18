import FenceAxis261

/-! A network must have an interior connection. Away
from the horizontal poles, its ends lie on opposite sides
of the horizontal cut. The cut can only be crossed upwards. -/
open Set
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Chambers.Single (west east)
variable {r : Data} {u : Space}

theorem pole_sign (h : r.Ready) (hp : 0 < r.b)
    (hu : compact r.p.make u = 0) (hw : u.2 = 0) (hy : u.1.2 ≠ 0) :
    0 < u.1.2 * radial r.p.make u := by
  have ha := congrArg (fun v : Space => v.1.1) hu
  have hb := congrArg (fun v : Space => v.1.2) hu
  simp [compact,hw] at ha hb
  have he : ang r.p.make u.1 = 0 := by
    unfold ang
    linear_combination u.1.1*hb - u.1.2*ha
  have hd : radial r.p.make u = u.1.1 := by
    apply mul_right_cancel₀ hy
    simp [hom,Offset.Raw.make] at hb
    exact (sub_eq_zero.mp hb).symm
  rw [hd]
  rcases lt_or_gt_of_ne hy with ht|ht
  · have hn : ang r.p.make (-u.1.1,-u.1.2) = 0 := by
      simp [ang,hom] at he ⊢
      linear_combination -he
    have hk : r.b*(-u.1.2) < -u.1.1 := lt_of_not_ge fun he' => h.pole _ _ (neg_pos.mpr ht) he' hn
    exact mul_pos_of_neg_of_neg ht (neg_pos.mp ((mul_pos hp (neg_pos.mpr ht)).trans hk))
  exact mul_pos ht ((mul_pos hp ht).trans (lt_of_not_ge fun hh => h.pole _ _ ht hh he))

theorem no_circuit (h : r.Ready) (hp : 0 < r.b)
    (hpos : ∀ p, vel r.p.make p = 0 → 0 < det r.p.make p) : ¬circuit r.p.make := by
  intro hc
  obtain ⟨N⟩ := network_of_circuit hc
  have hw (u : Space) (hu : u ∈ N.knots) : u.2 = 0 := by
    obtain ⟨_,hk,ha|ha⟩ := N.isSaddle hu
    · exact ((hpos _ (finite_zero ha.1.ne' hk).2).not_gt ha.2).elim
    exact ha.1
  let V := fun u : Space => u.1.2
  have hz (u : Space) (hu : u ∈ N.knots) : V u ≠ 0 := by
    intro he
    change u.1.2 = 0 at he
    have hn := (N.isSaddle hu).1.1
    rw [hw u hu,he] at hn
    rcases le_total u.1.1 0 with ht|ht
    · have he' : u = west := Prod.ext (Prod.ext (by change u.1.1=-1; nlinarith only [hn,ht]) he) (hw u hu)
      obtain ⟨b,z,hs⟩ := N.leaves hu
      have hh := west_block h hs.orbit (he' ▸ hs.start) hs.stop
      rw [hw b hs.right] at hh
      exact lt_irrefl _ hh
    have he' : u = east := Prod.ext (Prod.ext (by change u.1.1=1; nlinarith only [hn,ht]) he) (hw u hu)
    obtain ⟨a,z,hs⟩ := N.enters hu
    have hh := east_block h hs.orbit hs.start (he' ▸ hs.stop)
    rw [hw a hs.left] at hh
    exact lt_irrefl _ hh
  have hs : N.Sided V := by
    apply N.sided_of_up (fun _ _ => by unfold V; fun_prop) hz
    · intro a b z e t
      exact (e.orbit.Y t).differentiableAt
    intro a b z e t hy
    change (z t).1.2=0 at hy
    have hu : (z t).2 ≠ 0 := fun he => e.orbit.moving t (zero_axis r (e.orbit.mem t) hy he)
    change 0 < deriv (fun t => (z t).1.2) t
    rw [(e.orbit.Y t).deriv]
    simpa [compact,hom,Offset.Raw.make,hy] using mul_pos h.offset (sq_pos_of_ne_zero hu)
  obtain ⟨a,b,z,e,he⟩ := N.inner_link
  obtain ⟨ha,hb⟩ := Network.pole_radial e (hw _ e.left) (hw _ e.right) he
  have hl := pole_sign h hp (N.isSaddle e.left).2.1 (hw _ e.left) (hz _ e.left)
  have hr := pole_sign h hp (N.isSaddle e.right).2.1 (hw _ e.right) (hz _ e.right)
  rcases hs with hs|hs
  · exact (mul_neg_of_pos_of_neg (hs _ (N.knot_mem e.left)) ha).not_gt hl
  exact (mul_neg_of_neg_of_pos (hs _ (N.knot_mem e.right)) hb).not_gt hr

end Chambers.Fence
