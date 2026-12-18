import GlideSide261
import SweepRepel261
import HyperNear261

/-! An arbitrarily small shear of the earlier field makes
the comparison strict at oblique boundary equilibria. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel.Rail
open Chambers.Affine
variable {f g : Coeff} {K : Set Plane} {p q : Plane} {s t : ℝ} {r : Rail g}

def vertical (s : ℝ) : Matrix2 := ((1,s),(0,1))
def bend (f : Coeff) (s : ℝ) := leftPair f (vertical s)

theorem unit (s : ℝ) : determinant (vertical s) = 1 := by simp [vertical,determinant,wedge]

theorem bend_zero (f : Coeff) : bend f 0 = f := by
  rw [bend,show vertical 0 = Id2 by simp [vertical,Id2],Node.left_id]

theorem bend_cont (f : Coeff) : Continuous (bend f) :=
  SaddleForm.left_cont continuous_const (by unfold vertical; fun_prop)

theorem fixed (f : Coeff) (s : ℝ) : zeros (bend f s) = zeros f :=
  Node.left_zeros (by rw [unit]; norm_num) _

theorem index (f : Coeff) (s : ℝ) (p : Plane) : det (bend f s) p = det f p := by
  rw [bend,SaddleForm.det_left,unit,one_mul]

theorem bend_hom (f : Coeff) (s : ℝ) (p : Plane) (w : ℝ) :
    hom (bend f s) p w = hom f p w+(0,s*(hom f p w).1) := by
  rw [bend,SaddleForm.left_spec]
  ext <;> simp [act,vertical,add_comm]

theorem bend_vel (f : Coeff) (s : ℝ) (p : Plane) :
    vel (bend f s) p = vel f p+(0,s*(vel f p).1) := bend_hom _ _ _ _

theorem bend_join (hf : f ∈ Chambers.U) (ht : 0 < tr f 0) :
    ∃ s > (0:ℝ), JoinedIn Chambers.U f (bend f s) ∧ 0 < tr (bend f s) 0 := by
  have he : Tendsto (bend f) (𝓝[>] 0) (𝓝 f) := by
    have he := (bend_cont f).tendsto 0
    rw [bend_zero] at he
    exact he.mono_left nhdsWithin_le_nhds
  have hc : Continuous (fun f : Coeff => tr f 0) := by unfold tr; fun_prop
  exact (eventually_mem_nhdsWithin.and (he.eventually ((Duet.Hyper.near_join hf).and
    (continuousAt_const.eventually_lt hc.continuousAt ht)))).exists

theorem high (f : Coeff) (p : Plane) : hom f p 0 = (1/2:ℝ) • (vel f p+vel f (-p))-vel f 0 := by
  ext <;> simp [vel,hom] <;> ring

theorem Shift.high (h : Shift f g t) (v : Plane) : hom g v 0 = hom f v 0 := by
  rw [Rail.high,Rail.high,h,h,h]
  ext <;> simp; ring

theorem Shift.within (h : Shift f g t) (ht : 0 < t) (hs : 0 < s) (hk : r.Side K) : Within (bend f s) g K := by
  intro p hp
  have hh : 0 ≤ r.L p := hp.elim (hk.ok _) fun h => (hk.inside h).le
  have hu : vel f p = vel g p - (0,t*p.2) := eq_sub_of_add_eq (h p).symm
  rw [bend_vel,hu,show wedge (vel g p) (vel g p-(0,t*p.2)+(0,s*((vel g p-(0,t*p.2)):Plane).1)) =
    t*r.c*p.2^2*r.L p+s*(vel g p).1^2 by simp [wedge,r.field,L,S]; ring]
  exact add_nonneg (mul_nonneg (mul_nonneg (mul_pos ht r.scale).le (sq_nonneg _)) hh)
    (mul_nonneg hs.le (sq_nonneg _))

theorem Shift.far (h : Shift f g t) (r : Rail g) (hg : LeadingRegular g) (hs : 0 < s) :
    StrictEnd (bend f s) g K := by
  intro v hv _ ha
  have he : hom (bend f s) v 0 = hom g v 0+(0,s*(hom g v 0).1) := by rw [bend_hom,h.high]
  have hn : (hom g v 0).1 ≠ 0 := by
    intro hh
    have hf : hom (bend f s) v 0 = hom g v 0 := by rw [he,hh,mul_zero]; exact add_zero _
    have ht : ang g v = 0 := by unfold ang at ha ⊢; rwa [hf] at ha
    have hx := (r.pole (q:=(v,0)) hg rfl hv ht).1
    unfold ang at ht
    rw [hh,mul_zero,sub_zero] at ht
    exact hg _ hv (Prod.ext hh ((mul_eq_zero.mp ht).resolve_left hx))
  rw [he,show wedge (hom g v 0) (hom g v 0+(0,s*(hom g v 0).1)) = s*(hom g v 0).1^2 by
    simp [wedge]; ring]
  exact mul_pos hs (sq_pos_of_ne_zero hn)

theorem Side.excluded (hk : r.Side K) (ht : 0 < t) (he : Shift f g t)
    (hy : ∀ p : Plane, vel g p = 0 → p.2 = 0 → 0 ≤ det g p)
    (hd : 0 < det f 0) (hs' : 0 < tr f 0) (ht' : 0 < tr g 0)
    (hu : f ∈ Chambers.U) (ho : NoOrbit f) (hi : LeadingRegular g) (hfin : (zeros g).Finite) : False := by
  obtain ⟨s,hs,hj,htr⟩ := bend_join hu hs'
  have hd' : 0 < det (bend f s) 0 := by rw [index]; exact hd
  have hb : vel f 0 = 0 := by
    have he := he 0
    rw [hk.base] at he
    simpa [show ((0,0):Plane)=0 from rfl] using he.symm
  have hi' := he.within ht hs hk
  have hrot : Rotor (bend f s) := by
    apply inward_rotor hk.toRotor ht' ((fixed f s).symm.subset hb) hd' htr
    exact ((inner_open hk.closed).eventually_mem hk.toSweep.origin).mono fun p hp => hi' p (.inr hp)
  obtain ⟨z,hz,hsub,_⟩ := hk.toSweep.winds_local hi' (he.far r hi hs) hrot hd' htr hfin
  obtain ⟨p,hp,hv,_⟩ := hz.stationary hj.target_mem (Duet.Hyper.vacancy hj ho)
  exact hz.outside (hk.untouched ht he hy (hsub hp) ((fixed f s).subset hv) ▸ hp)

end Chambers.Wheel.Rail