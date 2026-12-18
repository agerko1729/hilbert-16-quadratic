import SctCool261
import SctBridge261

/-! Direct changes of coordinates and the combination of
    clock reversal with reflection preserve one marked
    positive equilibrium. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole key)
variable {f g : Coeff} {A : Matrix2} {P : Base} {t : ℝ}

theorem sole_push (h : Sole f) (hp : Pushes A 0 f g) : Sole g := by
  have he := hp.forward 0
  have hv := (hp.eigenvalues 0).2
  rw [h.1,act_zero,add_zero] at he
  rw [act_zero,add_zero] at hv
  refine ⟨he,h.2.1.trans_eq hv.symm,?_⟩
  intro p hz hn
  have hi := hp.inverse
  rw [act_zero,neg_zero] at hi
  have hv := hi.forward p
  rw [add_zero,hz,act_zero] at hv
  have hq : act (inv A) p≠0 := by
    intro e; exact hn (by rw [←act_inv A p hp.nonsingular,e,act_zero])
  rw [←(hi.eigenvalues p).2,add_zero]
  exact h.2.2 _ hv hq

theorem sole_reverse (h : Sole f) : Sole (reverse f) := by
  have hv (p : Plane) : vel (-f) p= -vel f p := by ext <;> simp [vel,hom] <;> ring
  have hd (p : Plane) : det (-f) p=det f p := by simp [det];ring
  apply sole_push (hp:=mirror_push (-f))
  refine ⟨by simp [hv,h.1],by rw [hd];exact h.2.1,?_⟩
  intro p hz hn
  rw [hv,neg_eq_zero] at hz
  rw [hd];exact h.2.2 _ hz hn

theorem reverse_tr (f : Coeff) : tr (reverse f) 0= -tr f 0 := by simp [reverse,reflect,tr];ring
theorem reverse_key (f : Coeff) : key (reverse f)=key f := by simp [key,reverse,reflect];ring
theorem reverse_cont : Continuous reverse := reflect_cont.comp continuous_neg
theorem reverse_good (f : Coeff) : reverse f∈U ↔ f∈U := (reflect_U _).trans (neg_U _)
theorem reverse_joins (h : JoinedIn U f g) : JoinedIn U (reverse f) (reverse g) := orient_joined (true,true) h
theorem reverse_sizes (f : Coeff) : sizes (reverse f) 0=sizes f 0 := by
  simpa [reverse,flipY_zero] using ((sizes_neg f 0).trans (sizes_reflect (-f) 0)).symm

theorem reverse_avoids (h : ¬neutral (reverse f)) : ¬neutral f := by
  intro hn
  have he := Chambers.reverse_neutral hn
  rw [neg_one_smul] at he
  exact h ((reflect_frame (-f)).carry_neutral he)

def reverseA (A : Matrix2) := compose mirror2 (compose A mirror2)
theorem reverse_det (A : Matrix2) : determinant (reverseA A)=determinant A := by
  rw [reverseA,det_comp,det_comp,show determinant mirror2= -1 by simp [mirror2,determinant,wedge]]
  ring

theorem reverse_push (hp : Pushes A 0 f g) : Pushes (reverseA A) 0 (reverse f) (reverse g) := by
  have hm := mirror_push (reverse f)
  rw [show reflect (reverse f)= -f from reflect_twice _] at hm
  simpa only [act_zero,add_zero,reverseA,reverse] using (hm.comp (negate_push hp)).comp (mirror_push (-g))

theorem Base.op_shear (P : Base) (t : ℝ) : P.op.F 0 (-t)=reverse (P.F 0 t) := by
  apply pair_inj
  funext v
  have h (g : Coeff) : pairH (reverse g) v= -(flipY (pairH g (flipY v.1,v.2))) := by
    ext <;> simp [pairH,reverse,reflect,hom,flipY]; ring
  rw [h,Base.F,Base.F,leftPair_spec,leftPair_spec,Base.op_eq,h]
  ext <;> simp [Base.B,Base.op,Base.z,act,flipY]; ring

theorem Base.normC (P : Base) : P.C 0=1+P.z^2 := by
  nlinarith only [P.radius 0,show 0≤P.C 0 from Real.sqrt_nonneg _,sq_nonneg P.z]
theorem Base.op_stop (P : Base) : P.op.stop 0=P.stop 0 := by
  simp [Base.stop,Base.normC,Base.op,Base.z]

theorem Base.vertical {P : Base} {t : ℝ} (ht : |t|<P.stop 0) : 0<1+t*P.z := by
  have he : |t| *(1+P.z^2)<2 := by rwa [Base.stop,Base.normC,lt_div_iff₀ (by positivity)] at ht
  have hk : 2*|P.z|≤1+P.z^2 := by nlinarith only [sq_abs P.z,sq_nonneg (|P.z|-1)]
  have hp := neg_abs_le (t*P.z)
  rw [abs_mul] at hp
  linarith only [he,hp,mul_le_mul_of_nonneg_left hk (abs_nonneg t)]

theorem Base.Valid.backFace (h : P.Valid) (ht : |t|<P.stop 0) : Face (P.prepared t) := by
  apply horizontal (by simp [vel,hom,Base.prepared]) rfl h.slope h.width h.middle
    (show 0<1+P.z^2 by positivity) (Base.vertical ht)
  · change 0<P.w*P.z^2-(P.d-2*P.z+t*P.k)*P.z*P.k+(1+t*P.z)*P.k^2
    linarith only [h.coeff]
  change -P.z-(1+P.z^2)*P.z/P.k<0
  have hk := h.slope
  have hz := h.pos
  have he : 0<(1+P.z^2)*P.z/P.k := by positivity
  linarith only [hz,he]

end Chambers.Sct
