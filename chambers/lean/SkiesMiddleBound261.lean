import SkiesMiddleFinite261

/-! Open rectangular tests at a central mark. The abscissa
of the remaining saddle follows from the sum of roots. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Chart Wheel Trine
variable {f g : Coeff} {p q r : Plane} {w : Data}
def distB (f : Coeff) (p q r : Plane) := f 1/f 3+p.1+q.1+r.1
def signB (f : Coeff) (p q r : Plane) := -f 3*q.1-(f 3-1)*distB f p q r
def negB (f : Coeff) (p q r : Plane) := tr f (-distB f p q r,f 6/distB f p q r)
def PosB (f : Coeff) (p q r : Plane) := Three f p q r ∧ 0<signB f p q r

theorem start_dist (h : w.Roots) : distB w.f w.p w.q w.r=w.B := by
  unfold distB;rw [h.grad,h.k_id,w.pole,w.zenith,w.mark]
  unfold Data.D;rw [mul_div_cancel_left₀ _ h.posK.ne'];ring
theorem start_sign (h : w.Roots) : signB w.f w.p w.q w.r=test w := by
  unfold signB;rw [start_dist h,h.k_id,w.zenith];unfold test;ring
theorem start_neg (h : w.Roots) : negB w.f w.p w.q w.r=tr w.f w.s := by
  unfold negB;rw [start_dist h,w.seat,show w.f 6=1 from w.param 1]

theorem PosB.cast (h : PosB f p q r) (ha : Rect f) :
    ∃w:Data,w.Roots ∧ 0<test w ∧ Pushes ((1,0),(0,f 6)) 0 w.f f ∧
      act ((1,0),(0,f 6)) w.q+0=q ∧ tr w.f w.s=negB f p q r := by
  obtain ⟨h,hv⟩ := h
  obtain ⟨b,hb,he,hp,hq,hr,hf⟩ := FourRoots.extract ⟨ha,.inr ⟨h.k,h.high⟩⟩ h.angle h.k
    h.first h.second h.third h.order h.neg h.pos
  let w := Data.castRow b (f 4)
  have hw : w.Roots := Data.cast_roots _ _ hb
  have hm := hw.scale hb.angle
  have hs : w.F b.a=f := (Data.cast_field b (f 4) hb.angle).trans hf
  rw [hs,he] at hm
  have hk : f 3=w.k := by rw [←hf,hb.rectangle];rfl
  have hd : f 1=w.D := by
    have hv := congrArg (fun g:Coeff=>g 1) hf
    rw [hb.rectangle] at hv
    change b.data.d=f 1 at hv
    rw [←hv]
    simp [FourRoots.Row.data,Duet.Hyper.Data.d,Data.D,w,Data.castRow,show b.k≠0 from hw.posK.ne'];ring
  have h₁ : p.1= -w.A := by rw [←hp];simp [w,Data.castRow,FourRoots.Row.p,pt]
  have h₂ : q.1= -w.C := by rw [←hq];simp [w,Data.castRow,FourRoots.Row.q,pt]
  have h₃ : r.1=w.v := by rw [←hr];rfl
  have hB : distB f p q r=w.B := by
    unfold distB;rw [h₁,h₂,h₃,hk,hd,Data.D,mul_div_cancel_left₀ _ hw.posK.ne'];ring
  have hj : signB f p q r=test w := by unfold signB test;rw [hB,h₂,hk];ring
  have he' : w.row b.a=b := Data.cast_id _ _
  refine ⟨w,hw,hj ▸ hv,hm,by rw [←he,Data.scale_q,he',hq],?_⟩
  unfold negB;rw [hB,←(hm.eigenvalues w.s).1,w.seat]
  simp [act,div_eq_mul_inv]

theorem pass_ceiling {M : Matrix2} {u : Plane} (a : Pushes M u f g)
    (hc : Tests.Ceiling (field f) p) : Tests.Ceiling (field g) (act M p+u) := by
  apply Tests.Ceiling.unpush a.inverse
  simpa [act_add,inv_act _ _ a.nonsingular,add_assoc] using hc

theorem PosB.count (h : PosB f p q r) (ha : Rect f) (ht : tr f q≠0) : Tests.Ceiling (field f) q := by
  obtain ⟨w,hw,hb,hm,hq,_⟩ := h.cast ha
  rw [←hq] at ht ⊢
  exact pass_ceiling hm (ceiling hw hb.le ((hm.eigenvalues _).1.symm.trans_ne ht))
theorem PosB.sink (h : PosB f p q r) (ha : Rect f) (ht : tr f q<0) : Tests.Signed (field f) q (-1) := by
  obtain ⟨w,hw,hb,hm,hq,_⟩ := h.cast ha
  rw [←hq] at ht ⊢
  exact signed_forward hm (strong_sink hw ((hm.eigenvalues _).1.symm.trans_lt ht) hb.le)
theorem source_sign (h : w.Roots) (ht : 0<tr w.f w.q) (he : Fence.Strict (field w.f) w.q) :
    Tests.Signed (field w.f) w.q 1 := by
  have hi := ht.trans_eq (field_trace _ _).symm
  rw [h.spec] at he hi ⊢
  refine ⟨he.subsingle (center_level h),fun G hG hs=>⟨by linarith only [hi],?_⟩⟩
  intro P x hP;linarith only [he G hs P x hP]
theorem PosB.source (h : PosB f p q r) (ha : Rect f) (hn : negB f p q r≤0) (ht : 0<tr f q) :
    Tests.Signed (field f) q 1 := by
  obtain ⟨w,hw,hb,hm,hq,hd⟩ := h.cast ha
  rw [←hq] at ht ⊢
  have hr := ht.trans_eq (hm.eigenvalues _).1
  exact signed_forward hm (source_sign hw hr (contracts hw hb.le hr.le (.inl (hd.trans_le hn))))
end Chambers.Skies.Median