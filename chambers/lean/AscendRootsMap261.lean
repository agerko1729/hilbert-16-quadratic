import AscendMirror261
import BothClean261

/-! Transfer a positive offset triple into the one-direction
model. Orientation and the direction of time follow from the
source trace forced by the saturated profile. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Offset (Raw)
open Bautin (model)
variable {p : Raw} {m : Plane} (w : (Tests.chart p).Roots)

def matrix : Matrix2 := ((w.matrix.a,w.matrix.c),(w.matrix.b,w.matrix.d))
theorem mat (z : Plane) : act (matrix w) z+0=w.change.map z := rfl

theorem push_model : Pushes (matrix w) 0 (w.change.scale • p.make) (model w.params) := by
  apply Binest.push_vel
  · simpa only [matrix,Affine.determinant,wedge,FourCycles.Perko.Mat.det,mul_comm] using w.det_nz
  intro z
  rw [add_zero,←field_eval,model_field,vel,smul_hom,act_scale]
  change w.params.field.eval (w.matrix.apply z)=w.change.scale • w.matrix.apply (vel p.make z)
  rw [←field_eval,Tests.spec]
  exact w.velocity z

theorem strong_model (hy : 0<m.2) (he : vel p.make m=0) (ht : tr p.make m≠0)
    (hn : 3≤(sizes p.make m).2) : Nonempty (Stack w.params (w.change.map m)) := by
  have hm := push_model w
  have hz : vel (model w.params) (w.change.map m)=0 := by
    rw [←mat,hm.forward,vel,smul_hom,show hom p.make m 1=0 from he,smul_zero,act_zero]
  have hs := (sizes_scale w.change.nz p.make m).trans (hm.sizes_eq m)
  rw [mat] at hs
  rw [hs] at hn
  rw [←field_trace,Tests.spec] at ht
  have ht' : w.params.field.trace (w.change.map m)≠0 := by
    rw [Tests.Roots.scalar];exact mul_ne_zero w.change.nz ht
  apply stack (Tests.Roots.mot w hy) ((evalu _ _).trans hz) ht'
  simpa only [sizes,model_field] using hn

theorem directed_model (hb : 0<w.change.scale) (hf : p.make∈U) :
    JoinedIn U p.make (model w.params) := by
  have h : 0<Affine.determinant (matrix w) := by
    change 0<w.change.scale*w.s⁻¹-0*0
    simpa using mul_pos hb (inv_pos.mpr w.hs)
  have hs := joined_scale hf hb
  exact hs.trans ((push_model w).joined h hs.target_mem)

theorem raw_reach {x : U} (hq : 0<p.q) (hk : p.q<1) (hgap : p.B^2+4*(1-p.q)*p.C<0)
    (hN : 0<p.N) (hz : (p.make,m)∈fired) (hy : 0<m.2) (hj : JoinedIn U x.val (reflect p.make)) :
    ConnectedComponents.mk x∈Bautin.attached := by
  obtain ⟨w⟩ := Tests.roots hN
  have ht : 0<tr p.make m := by simpa using hz.1.2
  obtain ⟨s⟩ := strong_model w hy hz.1.1 ht.ne' hz.2.2
  have hp : OneSide w.params := by
    refine ⟨div_pos w.hr w.hs,hq,hk,?_⟩
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    have hB : p.B≠0 := w.B_ne
    rw [show 1+4*(1-p.q)*(p.C/p.B^2)=(p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos hgap (sq_pos_of_ne_zero hB)
  have hs := (s.profile hp).2.1
  rw [Tests.Roots.scalar] at hs
  rw [←field_trace,Tests.spec] at ht
  have hb := pos_of_mul_pos_left hs ht.le
  exact reached hp s (hj.trans (reflected_path _ (directed_model w hb hz.2.1)))

end Chambers.Ascend
