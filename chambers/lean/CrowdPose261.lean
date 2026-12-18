import CrowdBow261
import SecRepresent261
/-! The occupied sector in outward-angle coordinates.
Following the conjugation and interval calculations of
SecMatrix261 and SecRepresent261. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel
open Node.Elliptic (F M reachTime detM_pos rate_sign D_pos detM)
open Node (Focus left_tag jac_left)
variable {f : Coeff} {a b t : ℝ} {s : Plane}

structure Gaze (a b : ℝ) (f : Coeff) (s : Plane) : Prop extends TurnBase f a b where
  regular : f∈U
  station : vel f s=0
  saddle : det f s<0
  source : 0<tr f 0
  det_pos : 0<det f 0
  rotor : Rotor f
  occupied : Affine.occupied f 0

namespace Gaze
variable (h : Gaze a b f s)
include h

theorem focus : Focus (jac f 0) := by
  rw [Focus,trace_jac,determinant_jac];exact (occupied_focus h.occupied).2

theorem forward : 0 < (jac f 0).1.2 := by
  simpa [initial,act,wedge] using h.rotor.rot (1,0) (by simp)

theorem falls : Node.Elliptic.rate a b (jac f 0)<0 :=
  neg_pos.mp (pos_of_mul_pos_right (rate_sign h.pos h.focus) h.forward.le)

theorem duration : 0 < reachTime a b f := div_pos h.source (neg_pos.mpr h.falls)

theorem infinity (t : ℝ) : ¬badInfinity (F a b f t) ∧ angularTag (F a b f t)=1 :=
  Node.Elliptic.roots h.factor h.pos (regular_of_mem h.regular) t

theorem lead (t : ℝ) : leadingTag (F a b f t)=leadingTag f := left_tag (detM_pos h.pos t) _

theorem value (t : ℝ) :
    tr (F a b f t) 0 = (t-reachTime a b f)*Node.Elliptic.rate a b (jac f 0) := by
  rw [←trace_jac,F,jac_left,Node.Elliptic.slope,trace_jac]
  have he : reachTime a b f * (-Node.Elliptic.rate a b (jac f 0)) = tr f 0 := div_mul_cancel₀ _ (neg_pos.mpr h.falls).ne'
  linarith only [he]

theorem at_end : tr (F a b f (reachTime a b f)) 0=0 := by rw [h.value,sub_self,zero_mul]

theorem determinant_pos (t : ℝ) : 0<det (F a b f t) 0 := by
  rw [F,SaddleForm.det_left];exact mul_pos (detM_pos h.pos t) h.det_pos

theorem rotates (ht : t ∈ Icc 0 (reachTime a b f)) : Rotor (F a b f t) := by
  let g := F a b f t
  have ht' : 0≤tr g 0 := by rw [h.value];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.2) h.falls.le
  have hr : tr g 0 ≤ tr f 0 := by
    rw [←trace_jac g,show g=leftPair f (M a b t) from rfl,jac_left,Node.Elliptic.slope,trace_jac]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.1 h.falls.le)
  have hd : det f 0 ≤ det g 0 := by
    rw [show g=leftPair f (M a b t) from rfl,SaddleForm.det_left,detM]
    exact le_mul_of_one_le_left h.det_pos.le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (D_pos h.pos).le))
  have hx : Focus (jac g 0) := by
    rw [Focus,trace_jac,determinant_jac]
    linarith only [pow_le_pow_left₀ ht' hr 2,(occupied_focus h.occupied).2,hd]
  have hv : Node.Elliptic.rate a b (jac g 0)<0 := by
    rw [show g=leftPair f (M a b t) from rfl,jac_left,Node.Elliptic.flow,trace_jac]
    exact (sub_le_self _ (mul_nonneg ht.1 (mul_pos (D_pos h.pos) h.source).le)).trans_lt h.falls
  have hf := pos_of_mul_pos_left (rate_sign h.pos hx) (neg_pos.mpr hv).le
  exact ⟨by rw [F,SaddleForm.vel_left,h.rotor.base,act_zero],fun _ hp => pos_of_mul_pos_right (hx.sign hp) hf.le⟩

theorem lower (ht : t < reachTime a b f) : 0<tr (F a b f t) 0 := by
  rw [h.value];exact mul_pos_of_neg_of_neg (sub_neg.mpr ht) h.falls

theorem fixed (t : ℝ) (z : Plane) : vel (F a b f t) z=0 ↔ vel f z=0 := by
  change z∈zeros (leftPair f (M a b t)) ↔ z∈zeros f
  rw [Node.left_zeros (detM_pos h.pos t).ne']


theorem bow : Bow (F a b f (reachTime a b f)) s :=
  ⟨h.rotates ⟨h.duration.le,le_rfl⟩,h.at_end,h.determinant_pos _,(h.fixed _ s).mpr h.station,
    by rw [F,SaddleForm.det_left];exact mul_neg_of_pos_of_neg (detM_pos h.pos _) h.saddle,
    (h.infinity _).1,(h.lead _).trans h.degree,(h.infinity _).2⟩
end Gaze
end Chambers.Fence.Crowd

namespace Chambers.SecPair
open Node Node.Elliptic Chambers.Affine
open Fence.Crowd (Lobe Gaze)
variable {f g : Coeff} {a b c t : ℝ} {A N : Matrix2}
theorem build_lobe {v h d : ℝ} (hgap : 0<a) (hl : leadingTag (SecWeak.S a v h d)=2) (hf : fits (SecWeak.S a v h d) N)
    (hn : trace N=2) (hp : ∀ p : Plane,p≠0 → 0<wedge (act N p) p) :
    ∃ (P : Base) (s : ℝ), Lobe P ∧ P.W=SecWeak.S a v h d ∧ 0<s ∧ s<1 ∧ P.B s=(1-s) • N := by
  let z := -N.1.2
  have hz : 0<z := by simpa [z,wedge,act] using hp (1,0) (by simp)
  let x := (N.2.2-N.1.1)/z
  let u := N.2.1/z
  have hx : z*x=N.2.2-N.1.1 := mul_div_cancel₀ _ hz.ne'
  have hu : z*u=N.2.1 := mul_div_cancel₀ _ hz.ne'
  have hv (p : Plane) : wedge (act N p) p=z*(p.1^2-x*p.1*p.2+u*p.2^2) := by
    unfold act wedge z at *
    linear_combination p.1*p.2*hx-p.2^2*hu
  have ha : x^2<4*u := by
    have h := hp (x/2,1) (by simp)
    rw [hv] at h
    have he := pos_of_mul_pos_right h hz.le
    nlinarith only [he]
  obtain ⟨q,l,hq⟩ := hf
  let r := z*l
  have he : z*q= -1 := by
    have h := hq (1,0)
    rw [hv] at h
    simpa [ang,hom,SecWeak.S] using h.symm
  have hm (p : Plane) :
      ang (SecWeak.S a v h d) p=(p.1^2-x*p.1*p.2+u*p.2^2)*(-p.1+r*p.2) := by
    rw [hq,hv]
    unfold r;linear_combination (p.1^2-x*p.1*p.2+u*p.2^2)*p.1*he
  have h₁ := hm (0,1)
  have h₂ := hm (1,1)
  have h₃ := hm (-1,1)
  simp [ang,hom,SecWeak.S] at h₁ h₂ h₃
  let P : Base := ((x,u),(r,v))
  have he₁ : P.a=a := by change v+1-u-x*r=a;linarith only [h₂,h₃]
  have he₂ : -P.d=d := by change -(x+r)=d;linarith only [h₁,h₂,h₃]
  have he₃ : -P.h=h := by change -(x+r-r*u)=h;linarith only [h₁,h₂,h₃]
  let s := z/(1+z)
  have hs : 0<1+z := by linarith only [hz]
  have he₄ : P.W=SecWeak.S a v h d := by rw [Base.W,he₁,he₂,he₃];rfl
  have hv' : Lobe P := Fence.Crowd.lobe_of ha (he₁.symm ▸ hgap) (he₄.symm ▸ hl)
  refine ⟨P,s,hv',he₄,div_pos hz hs,(div_lt_one hs).mpr (by linarith),?_⟩
  unfold trace at hn
  have h₄ : z= -N.1.2 := rfl
  ext <;> simp [Base.B,Base.x,Base.u,P,s] <;> field_simp <;> linarith only [hx,hu,hn,h₄]


theorem pose {z : Plane} (h : Gaze a b f z) :
    ∃ (P : Base) (s c : ℝ) (A : Matrix2), Lobe P ∧ s∈Ioo 0 P.stop ∧ 0<c ∧
      0<determinant A ∧ Pushes A 0 (c • f) (P.F s) := by
  let t := reachTime a b f
  have ht := h.duration
  have hd := h.pos
  have hf := h.focus
  have hfac := h.factor
  obtain ⟨u,v,hh,d,c,A,hgap,_,hl,hc,hA,_,he⟩ := h.bow.framed
  let N := conjug A (M a b (-t))
  have hen : trace N=2 := by
    rw [(conjugate A N _ hA.ne' (conj_action hA.ne' _)).1]
    unfold trace M;ring
  obtain ⟨P,s,w,hW,hs,hs',hB⟩ := build_lobe hgap hl (fits_push ht (factor hfac t) he) hen (conj_positive hd ht hA)
  rw [←hW] at he
  let k:= (1-s)*c*determinant (M a b t)
  have hk : 0<k := mul_pos (mul_pos (sub_pos.mpr hs') hc) (detM_pos hd t)
  have hg : Pushes A 0 (k • f) (P.F s) := conjug_field he hB
  have hv := hg.eigenvalues 0
  simp only [act_zero,add_zero,smul_tr,smul_det] at hv
  have hu : tr (P.F s) 0^2<4*det (P.F s) 0 := by
    rw [hv.1,hv.2]
    rw [Focus,trace_jac,determinant_jac] at hf
    linarith only [mul_lt_mul_of_pos_left hf (sq_pos_of_pos hk)]
  exact ⟨P,s,k,A,w,⟨hs,P.earlier hs hs' hu⟩,hk,hA,hg⟩

end Chambers.SecPair
