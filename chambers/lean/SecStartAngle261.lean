import SecSliceCont261
import SecDecode261
import SecCaseOne261
import SecPositive261

/-! The canonical slice inverts the angle chart exactly,
so deformations can start at any interior resonance. -/
open Set
noncomputable section
namespace Chambers.SecPair.Base
open Node Node.Elliptic Chambers.Affine Wheel Gauge
variable {P : Base} {s t : ℝ}
def slice (P : Base) (s : ℝ) : Slice := (P.F s,(P.x,P.u))

theorem before_one (hs : s∈Ico (0:ℝ) P.stop) : s<1 := by
  linarith only [mul_nonneg hs.1 P.positive,P.scale hs.2]

theorem Valid.view (h : P.Valid) (hs : s∈Ico (0:ℝ) P.stop) : (P.slice s).Valid := by
  have hm : tr (P.F s) 0^2<4*det (P.F s) 0 := by
    rw [←sub_pos,P.test]
    nlinarith only [P.scale hs.2,mul_nonneg hs.1 P.positive]
  have hv : 0<(jac (P.F s) 0).1.2 := by
    simpa [initial,act,wedge] using (P.rotates hs).rot (1,0) (by simp)
  have ht : 0≤tr (P.F s) 0 := by rw [Base.mark];exact mul_nonneg hs.1 (by linarith only [h.pos])
  exact ⟨h.sole s,P.saddle s,h.1,unfit h.pos (h.fact s),
    leading_of_good_infinity (h.infinity s).1,h.leading s,ht,hm.le,hv⟩

theorem Valid.unitBack (h : P.Valid) (hs : s∈Ico (0:ℝ) P.stop) :
    let w := P.slice s
    w.c • w.back=P.W := by
  let w:=P.slice s
  let t:=s/(1-s)
  have h₂ := before_one hs
  have ht : w.duration=t := time_eq P h₂ h.pos
  let r:=(1-s)*determinant (L P.x P.u t)
  have hr : 0<r := mul_pos (sub_pos.mpr h₂) (Gauge.positive h.1 t)
  have hk : w.back=r • P.W := by
    have he (q : Plane) : act w.matrix (act (P.B s) q)=r • q := by
      rw [Slice.matrix,ht,B_eq _ h₂]
      change act (L P.x P.u (-t)) (act ((1-s) • L P.x P.u t) q)=r • q
      have hf : act ((1-s) • L P.x P.u t) q=(1-s) • act (L P.x P.u t) q := by
        ext <;> simp [act] <;> ring
      rw [hf,act_scale]
      have h := Gauge.clear P.x P.u (-t) q
      rw [neg_neg] at h
      rw [h,smul_smul]
    apply pair_inj;funext z
    change pairH (leftPair (leftPair P.W (P.B s)) w.matrix) z=_
    rw [leftPair_spec,leftPair_spec,he]
    exact (smul_hom ..).symm
  have hw : w.c=r⁻¹ := by
    unfold Slice.c SecWeak.clock
    rw [hk,smul_det,W,(SecWeak.origin ..).2.2,mul_one,Real.sqrt_sq hr.le]
  change w.c • w.back=_
  rw [hw,hk,inv_smul_smul₀ hr.ne']

theorem Valid.invert (h : P.Valid) (hs : s∈Ico (0:ℝ) P.stop) : (P.slice s).model=P := by
  let w:=P.slice s
  have he : w.c • w.back=P.W := h.unitBack hs
  have h₁ : w.raw=Id2 := by
    change (peg 1,act (jac (w.c • w.back) 0) (peg 1))=_
    rw [he];simp [W,SecWeak.S,peg,act,jac,Id2]
  have h₂ : w.A=Id2 := by rw [Slice.A,h₁];simp [inv,adj,Id2,determinant,wedge]
  have h₃ : w.W=P.W := by
    change change w.A 0 (w.c • w.back)=P.W
    rw [h₂,he,change_id]
  symm
  apply Slice.recover_model (w:=w) _ _ h₃.symm
  · simp only [Slice.X,Slice.k,Slice.j,h₁,Id2,mul_zero,sub_zero,one_mul];rfl
  simp [Slice.Y,Slice.k,Slice.j,h₁,Id2];rfl

theorem Valid.start_time (h : P.Valid) (hs : s∈Ioo (0:ℝ) P.stop) : (P.slice s).atTime=s := by
  let w:=P.slice s
  have he : w.c • w.back=P.W := h.unitBack ⟨hs.1.le,hs.2⟩
  have hv : w.k=1 := by
    change (act (jac (w.c • w.back) 0) (peg 1)).2=1
    rw [he];simp [W,SecWeak.S,peg,act,jac]
  have hs' := before_one (show s∈Ico 0 P.stop from ⟨hs.1.le,hs.2⟩)
  have ht : w.duration=s/(1-s) := time_eq P hs' h.pos
  change w.atTime=s
  unfold Slice.atTime
  rw [hv,ht]
  have he := (sub_pos.mpr hs').ne'
  field_simp
  ring

end Chambers.SecPair.Base
