import HingeGustStamp261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}

theorem low_scale (h:leadingTag f= -2) (hs:0<s):leadingTag (s • f)= -2:=by
  apply Binary.negdef_iff.mpr
  intro x y hv
  have hu:=mul_neg_of_pos_of_neg (sq_pos_of_pos hs) (Binary.negdef_iff.mp h x y hv)
  simp only [Binary.halfJac,Pi.smul_apply,smul_eq_mul] at hu ⊢
  linarith only [hu]
theorem hot_scale (h:Hot f z) (hs:0<s):Hot (s • f) z:=by
  obtain ⟨ha,hb,hc,hd⟩:=h
  refine ⟨zero_smul ha _,by rw [smul_det];exact mul_neg_of_pos_of_neg (sq_pos_of_pos hs) hb,
    by rw [smul_tr];exact mul_pos hs hc,?_⟩
  intro v hv hh
  rw [smul_ang,mul_eq_zero] at hh
  rw [spin_smul];exact mul_pos hs (hd v hv (hh.resolve_left hs.ne'))
theorem jac_smul (s:ℝ) (f:Coeff) (m z:Plane):act (jac (s • f) m) z=s • act (jac f m) z:=by
  ext <;>simp [act,jac] <;>ring
def View (p:Vec) (f:Coeff) (m z:Plane):Prop:=∃(M:Matrix2) (s:ℝ),0<determinant M ∧ 0<s ∧
  Pushes M m (s • raw p) f ∧ act M pole+m=z
structure Post (f:Coeff) (m z:Plane):Prop where
  room:Corners.Room f m
  flat:tr f m=0
  ccw:Direct f m
  hot:Hot f z
theorem Post.off (h:Post f m z):m≠z:=by rintro rfl;exact h.hot.2.1.not_ge h.room.det.le
theorem Direct_pull (h:Direct f m) (ha:Pushes M u f g) (hd:0<determinant M):Direct g (act M m+u):=by
  intro v hv
  rw [←act_inv M v hd.ne'] at hv ⊢
  rw [spin_push ha]
  exact mul_pos hd (h _ (fun he=>hv (by rw [he,act_zero])))
theorem Post.push (h:Post f m z) (ha:Pushes M u f g) (hd:0<determinant M):Post g (act M m+u) (act M z+u):=
  ⟨⟨Map.low ⟨_,_,ha,hd⟩ h.room.low,zero_push ha h.room.zero,by rw [(ha.eigenvalues m).2];exact h.room.det⟩,
    (ha.eigenvalues m).1.trans h.flat,Direct_pull h.ccw ha hd,h.hot.push ha hd⟩
theorem Post.scale (h:Post f m z) (hs:0<s):Post (s • f) m z:=
  ⟨⟨low_scale h.room.low hs,zero_smul h.room.zero s,by rw [smul_det];exact mul_pos (sq_pos_of_pos hs) h.room.det⟩,
    by rw [smul_tr,h.flat,mul_zero],fun v hv=>by rw [spin_smul];exact mul_pos hs (h.ccw v hv),hot_scale h.hot hs⟩
theorem View.post (h:View p f m z) (hp:p∈Ore.City):Post f m z:=by
  obtain ⟨M,s,hd,hs,h,hz⟩:=h
  have hh:Post (raw p) 0 pole:=⟨hp.room,Ore.flat ..,hp.direct,hp.hot⟩
  simpa only [act_zero,zero_add,hz] using (hh.scale hs).push h hd
theorem rescale (h:Pushes M u f g) (s:ℝ):Pushes M u (s • f) (s • g):=by
  refine ⟨h.nonsingular,fun w=>?_⟩
  have hm:=h.action w
  unfold pairH at hm ⊢
  rw [smul_hom,smul_hom,act_scale,hm]
theorem View.advance (h:View p f m z) (hs:0<s) (ha:Pushes M u (s • f) g) (hd:0<determinant M):
    View p g (act M m+u) (act M z+u):=by
  obtain ⟨N,t,hn,ht,h,hz⟩:=h
  refine ⟨compose M N,s*t,by rw [det_comp];exact mul_pos hd hn,mul_pos hs ht,?_,?_⟩
  · rw [mul_smul];exact (rescale h s).comp ha
  rw [act_comp,←add_assoc,←act_add,hz]

end Pier

end Chambers.Hinge
