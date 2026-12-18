import AscendShelfDrift261

/-! An explicit first integral of the horizontal
variation on the trace sheet. Translations in the
new coordinates give compatible short motions. -/
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
variable {p : Params} {v : Site}

def scale (p : Params) (a : ℝ) := Real.exp (Real.log (room p a)/p.k)
theorem scale_pos (p : Params) (a : ℝ) : 0<scale p a := Real.exp_pos _

def label (p : Params) := (p.e-offset p*(1-p.A))/scale p p.A
def forcing (p : Params) (a b : ℝ) := offset p*(1-a)+b*scale p a
def glide (i b : ℝ) (v : Site) (t : ℝ) : Site :=
  let p := form v
  (v.1,p.A+i*t,forcing p (p.A+i*t) (label p-b*t),v.2.2.2)

@[simp] theorem label_force (p : Params) : forcing p p.A (label p)=p.e := by
  unfold forcing label;rw [div_mul_cancel₀ _ (scale_pos p _).ne'];ring

@[simp] theorem same (i b : ℝ) (v : Site) : glide i b v 0=v := by
  unfold glide;simp only [mul_zero,sub_zero,add_zero,label_force];rfl

@[simp] theorem translated (i b : ℝ) (v : Site) (t : ℝ) :
    label (form (glide i b v t))=label (form v)-b*t := by
  let p := form v
  let a := p.A+i*t
  change (forcing p a (label p-b*t)-offset p*(1-a))/scale p a=label p-b*t
  rw [forcing,add_sub_cancel_left,mul_div_cancel_right₀ _ (scale_pos p a).ne']

theorem action (i b : ℝ) (v : Site) (s t : ℝ) :
    glide i b (glide i b v s) t=glide i b v (s+t) := by
  let p := form v
  change (v.1,p.A+i*s+i*t,forcing p (p.A+i*s+i*t) (label (form (glide i b v s))-b*t),v.2.2.2)=_
  rw [translated,show p.A+i*s+i*t=p.A+i*(s+t) by ring,show label p-b*s-b*t=label p-b*(s+t) by ring]
  rfl

theorem regular (h : LargerSide (form v)) (hr : 0<room (form v) (form v).A) (i b : ℝ) :
    AnalyticAt ℝ (fun z : Site × ℝ => glide i b z.1 z.2) (v,0) := by
  have hq : 0<v.1.1 := h.left
  have hk : 0<1-v.1.1 := sub_pos.mpr h.right
  change 0<1+v.1.1-(1-v.1.1)*v.2.1 at hr
  apply ContDiffAt.analyticAt
  simp only [glide,label,forcing,offset,scale,room,form,Params.k]
  fun_prop (disch:=first | positivity | simpa using hr.ne' | simpa using hr)

theorem scaleD (h : LargerSide p) (hr : 0<room p p.A) :
    HasDerivAt (scale p) (-scale p p.A/room p p.A) p.A := by
  have hk : 0<p.k := sub_pos.mpr h.right
  have hd := (((hasDerivAt_id' p.A).const_mul p.k).const_sub (1+p.q)).log hr.ne'
  apply (hd.div_const p.k).exp.congr_deriv
  unfold scale room
  field_simp

def velocity (p : Params) (s b : ℝ) : Base :=
  (s*p.direction.A,s*p.direction.e-b*scale p p.A,s*rate p+b*scale p p.A*p.A)

theorem rates (h : LargerSide (form v)) (w : Focused (form v)) (hr : 0<room (form v) (form v).A)
    (s b : ℝ) :
    HasDerivAt (fun t => base (form (glide (s*(form v).direction.A) b v t))) (velocity (form v) s b) 0 := by
  let p := form v
  let i := s*p.direction.A
  let a := fun t => p.A+i*t
  let e := fun t => forcing p (a t) (label p-b*t)
  let y := velocity p s b
  have h₀ : a 0=p.A := by simp [a]
  have he₀ : e 0=p.e := by simp [e,h₀]
  have ha : HasDerivAt a i 0 := by simpa only [mul_one] using ((hasDerivAt_id' (0:ℝ)).const_mul i).const_add p.A
  have he : HasDerivAt e y.2.1 0 := by
    have hs : HasDerivAt (scale p) (-scale p p.A/room p p.A) (a 0) := by rw [h₀];exact scaleD h hr
    apply (((ha.const_sub 1).const_mul (offset p)).fun_add
      ((((hasDerivAt_id' (0:ℝ)).const_mul b).const_sub (label p)).fun_mul (hs.comp 0 ha))).congr_deriv
    simp only [Function.comp_apply,h₀,y,velocity,mul_one,mul_zero,sub_zero,i]
    change 0<room p p.A at hr
    rw [slope_eq (p:=p) h hr]
    unfold label
    have := scale_pos p p.A
    field_simp;ring
  have hj : HasDerivAt (fun t => ceiling p (a t) (e t)+v.2.2.2) y.2.2 0 := by
    apply (((ha.fun_mul ((ha.const_mul p.C).fun_add he)).const_sub ((1+p.q)*p.t^2)).add_const _).congr_deriv
    simp only [y,velocity,h₀,he₀,i]
    rw [rate_eq (p:=p) h w];ring
  exact ha.prodMk (he.prodMk hj)

end Chambers.Ascend.Shelf