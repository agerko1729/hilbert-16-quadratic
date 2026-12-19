import HingeOreEdges261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {d t s k l h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}

open FourCycles (launch markRay)
open FourCycles.Confinement (HasRay)
open FourCycles (rayReturn_eq)
def triangle (x y:ℝ):Matrix2:=((1,0),(x,y))
theorem area (x y:ℝ):determinant (triangle x y)=y:=by simp [determinant,triangle,wedge]
theorem target (x y:ℝ):act (triangle x y) pole+0=pole:=by simp [act,triangle,pole]
theorem shoot (x y t:ℝ):act (triangle x y) (launch 0 t)+0=launch 0 t:=by simp [act,triangle,launch]
def same (f g:Coeff):Prop:=∀x,HasRay (field f) 0 x→HasRay (field g) 0 x ∧ ret g x=ret f x
theorem rays (h:Axis g) (e:FourCycles.Conjugacy (field f) (field g)) (hs:0<e.scale)
    (he:∀x,e.map (launch 0 x)=launch 0 x):same f g:=by
  intro x hx
  have ht:=e.firstHit hs hx.hit
  rw [ray_image _ he,he,he] at ht
  have hh:=rayReturn_eq hx.pos' ht
  exact ⟨⟨hx.pos,hh.symm ▸ hx.pos',(h.line _ hx.pos).ne',by rw [hh];exact (h.line _ hx.pos').ne',by rw [hh];exact ht⟩,hh⟩
theorem inlet (he:same f g) (hp:Inlet f):Inlet g:=by
  obtain ⟨y,hy,ha,hb⟩:=hp
  exact ⟨y,hy,fun _ hr=>(he _ (ha _ hr)).1,by change ret g y-y<0;rw [(he y (ha _ ⟨hy,le_rfl⟩)).2];exact hb⟩
theorem moved (hf:Weak f) (hy:0<y) (h:Pushes (triangle x y) 0 f g):Weak g:=by
  have hd:0<determinant (triangle x y):=by rw [area];exact hy
  have ht:=hf.1.hot.push h hd
  rw [target] at ht
  have he:=h.eigenvalues 0
  have hz:=zero_push h hf.1.axis.zero
  simp only [act_zero,add_zero] at he hz
  have hh:=congrArg (fun M=> (act M (1,0)).2) (h.derivative 0)
  rw [act_zero,add_zero,act_comp,act_comp] at hh
  have ha:Axis g:=by
    refine ⟨⟨(field_eval ..).trans hz,?_⟩,ht.1,?_⟩
    · rw [field_trace,field_det,he.1,he.2,←field_trace,←field_det];exact hf.1.axis.1.2
    simp [act,triangle] at hh
    nlinarith only [hh,mul_pos hy hf.1.axis.2.2]
  exact ⟨⟨Map.low ⟨_,_,h,hd⟩ hf.1.low,ha,ht⟩,he.1.trans hf.2.1,inlet (rays ha h.conjugacy zero_lt_one (shoot x y)) hf.2.2⟩
theorem slow (hf:Weak f) (hs:0<s):Weak (s • f):=by
  have he:tr (s • f) 0=0:=by rw [smul_tr,hf.2.1,mul_zero]
  have hl:leadingTag (s • f)= -2:=by
    apply Binary.negdef_iff.mpr
    intro x y hv
    have hu:=mul_neg_of_pos_of_neg (sq_pos_of_pos hs) (Binary.negdef_iff.mp hf.1.low x y hv)
    simp only [Binary.halfJac,Pi.smul_apply,smul_eq_mul] at hu ⊢
    linarith only [hu]
  have ht:Hot (s • f) pole:=by
    obtain ⟨ha,hb,hc,hd⟩:=hf.1.hot
    refine ⟨zero_smul ha _,by rw [smul_det];exact mul_neg_of_pos_of_neg (sq_pos_of_pos hs) hb,
      by rw [smul_tr];exact mul_pos hs hc,?_⟩
    intro v hv hh
    rw [smul_ang,mul_eq_zero] at hh
    have hp:=mul_pos hs (hd v hv (hh.resolve_left hs.ne'))
    simp [spin,wedge,act,jac,pole] at hp ⊢
    linarith only [hp]
  have ha:Axis (s • f):=by
    refine ⟨⟨(field_eval ..).trans (zero_smul hf.1.axis.zero s),?_⟩,ht.1,?_⟩
    · rw [field_trace,field_det,he,smul_det]
      have hh:=hf.1.room.det
      simp only [zero_pow (by decide:2≠0)]
      positivity
    simpa [jac] using mul_pos hs hf.1.axis.2.2
  exact ⟨⟨hl,ha,ht⟩,he,inlet (rays ha (clockChange f s hs.ne') hs (fun _=>rfl)) hf.2.2⟩

end Ore

end Chambers.Hinge
