import SctBase261

/-! In the saddle-direction chart, the limiting rotation
is a shear preserving the transverse velocity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
variable {f g : Coeff} {c : RChart}

theorem Range.form (h : Range c) : Chart.Form (Perturb.coefficients c.field) := by
  rw [←coeff]; exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,.inl ⟨h.pos,h.small,h.top⟩⟩

theorem Sector.infty (h : Sector f) : ¬badInfinity f ∧ angularTag f=3 ∧ leadingTag f=0 := by
  obtain ⟨A,u,c,hd,hp,hc,_⟩ := h.witness
  obtain ⟨hi,ha⟩ := hc.form.infty
  have hf : ¬badInfinity f := fun e => hi (hp.infinity e)
  obtain ⟨hl,ha'⟩ := Node.Elliptic.direct_tags hp hf hd
  obtain ⟨_,_,_,ht⟩ := hc.form.tags.resolve_right (by rw [←coeff];exact fun h => hc.small.not_gt h.1)
  exact ⟨hf,ha'.trans ha,hl.trans ht⟩

theorem horizontal (hz : vel f 0=0) (hl : f 9=0) (hk : 0<f 10)
    (hu : 0<f 3) (hv : f 3<f 10) (hy : 0<f 7) (hc : 0<f 5)
    (h₁ : 0<f 3*(f 11)^2-f 4*f 11*f 10+f 5*(f 10)^2)
    (h₂ : f 8-f 7*f 11/f 10<0) : Face f := by
  let g := Chart.process f
  have h := Chart.shear_direct hk.ne'
  have hp : Pushes (Chart.shear f) (Chart.offset f) f g := change_spec _ _ _ h.ne'
  have hg := Chart.processed hk.ne' hl
  have hq : g 3*f 10=f 3 := by
    apply mul_left_cancel₀ hk.ne'
    have he := congrArg Prod.fst (hp.boundary (1,0))
    simp [Chart.shear,act,hom,hl] at he
    linear_combination he
  have hw : g 5*(f 10)^3=f 3*(f 11)^2-f 4*f 11*f 10+f 5*(f 10)^2 := by
    apply mul_left_cancel₀ hk.ne'
    have he := congrArg Prod.fst (hp.boundary (-f 11,f 10))
    simp [Chart.shear,act,hom,hl] at he
    linear_combination he
  have he : vel g (Chart.offset f)=0 := by simpa only [hz,act_zero,zero_add] using hp.forward 0
  have hd : (f 8-f 7*f 11/f 10)*f 7+g 6=0 := (hg.transverse _).symm.trans (congrArg Prod.snd he)
  refine ⟨hl,hk.ne',hc.ne',hy,pos_of_mul_pos_left (hq.symm ▸ hu) hk.le,?_,?_,?_⟩
  · change g 3<1
    apply lt_of_mul_lt_mul_right _ hk.le
    rw [hq,one_mul];exact hv
  · exact pos_of_mul_pos_left (hw.symm ▸ h₁) (by positivity)
  change 0<g 6
  linarith only [hd,mul_neg_of_neg_of_pos h₂ hy]

namespace Base
variable (P : Base)

def A : Matrix2 := ((0,1),(-1,-P.z))
theorem detA : 0<determinant P.A := by simp [A,determinant,wedge]
def prepared (t : ℝ) : Coeff :=
  ![0,P.z+t*(1+P.z^2),-1-t*P.z,P.w,P.d-2*P.z+t*P.k,1+t*P.z,
    0,1+P.z^2,-P.z,0,P.k,P.z]

variable {P} (v : P.Valid) {t : ℝ}
include v
theorem Valid.shears (t : ℝ) : Pushes P.A 0 (P.F 0 t) (P.prepared t) := by
  apply Binest.push_vel P.detA.ne'
  intro p
  rw [add_zero,F,SaddleForm.vel_left]
  have he := v.zero
  unfold cubic at he
  apply Prod.ext <;> simp [prepared,A,B,k,w,act,W,vel,hom,SecWeak.S]
  · linear_combination -t*p.2^2*he
  linear_combination -p.2^2*he

theorem Valid.coeff : 0<P.w*P.z^2-(P.d-2*P.z)*P.z*P.k+P.k^2 := by
  have h := v.gap.pos (p:=(P.k+P.z^2,P.z)) (by simp [v.pos.ne'])
  have he := v.zero
  unfold cubic at he
  have h₁ : SecWeak.D P.a P.b (-P.h) (P.k+P.z^2,P.z)=
      (P.k+P.z^2+1)*(P.w*P.z^2-(P.d-2*P.z)*P.z*P.k+P.k^2) := by
    unfold SecWeak.D k w
    linear_combination -P.z*(P.a-1+P.d*P.z-P.z^2)*he
  have hk := v.slope
  exact pos_of_mul_pos_right (h₁ ▸ h) (by positivity)

theorem Valid.face (ht : 0≤t) : Face (P.prepared t) := by
  apply horizontal (by simp [vel,hom,prepared]) rfl v.slope v.width v.middle
    (show 0<1+P.z^2 by positivity) (show 0<1+t*P.z by have hz:=v.pos;positivity)
  · change 0<P.w*P.z^2-(P.d-2*P.z+t*P.k)*P.z*P.k+(1+t*P.z)*P.k^2
    linarith only [v.coeff]
  change -P.z-(1+P.z^2)*P.z/P.k<0
  have hh := v.slope
  have hz := v.pos
  have he : 0<(1+P.z^2)*P.z/P.k := by positivity
  linarith only [hz,he]

theorem Valid.sector (ht : 0≤t) : Sector (P.F 0 t) := ⟨_,_,P.detA,v.shears _,v.face ht⟩
theorem Valid.weak : Sector P.W := by simpa only [P.start] using v.sector (le_refl 0)

end Base
end Chambers.Sct
