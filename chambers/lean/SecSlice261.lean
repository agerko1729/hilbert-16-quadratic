import SecGauge261

/-! Continuous angle coordinates for a varying strong
focus, with the two affine equilibria fixed. They extend
to a repeated node with positive vertical coefficient. -/
open Set
noncomputable section
namespace Chambers.SecPair
open Node Node.Elliptic Chambers.Affine Wheel Gauge

abbrev Slice := Coeff × Plane
namespace Slice
variable (w : Slice)
def f := w.1
def x := w.2.1
def u := w.2.2
def rate := pace w.x w.u (jac w.f 0)
def duration := tr w.f 0/w.rate
def matrix := L w.x w.u (-w.duration)
def back := leftPair w.f w.matrix
def c := SecWeak.clock w.back
def raw := SecWeak.axis w.back (peg 1)
def A := inv w.raw
def W := SecWeak.snap w.back (peg 1)
def j := w.raw.2.1
def k := w.raw.2.2
def X := w.k*w.x-2*w.j
def Y := w.j^2-w.x*w.j*w.k+w.u*w.k^2
def model : Base := ((w.X,w.Y),(w.W 10-w.X,-w.W 11))
def atTime := w.duration/(w.k+w.duration)
def weight := (1-w.atTime)*w.c*determinant w.matrix
def slope := pace w.x w.u (jac w.f (peg 1))

structure Valid : Prop where
  sole : Sole w.f
  other : vel w.f (peg 1)=0
  hd : w.x^2<4*w.u
  fits : fits w.f (L w.x w.u 1)
  inf : LeadingRegular w.f
  lead : leadingTag w.f=0
  mark : 0≤tr w.f 0
  focus : tr w.f 0 ^2≤4*det w.f 0
  height : 0<(jac w.f 0).1.2

theorem raw_eq : w.raw=((1,0),(w.j,w.k)) := rfl
theorem det_raw : determinant w.raw=w.k := by rw [raw_eq];simp [determinant,wedge]
theorem peg_raw : act w.raw (peg 1)=peg 1 := by rw [raw_eq];simp [act,peg]
theorem push_slope (t : ℝ) :
    tr (leftPair w.f (L w.x w.u t)) (peg 1)=tr w.f (peg 1)+t*w.slope := by
  rw [←trace_jac,jac_left,Gauge.mark,trace_jac];rfl

variable {w}
namespace Valid
variable (h : w.Valid)
include h

theorem fact : Factored w.f (1/w.u) (-w.x/w.u) := fit (domain h.hd) h.fits
theorem hz : 0<w.rate := speed h.hd (by rw [trace_jac,determinant_jac];exact h.focus) h.height
theorem time : 0≤w.duration := div_nonneg h.mark h.hz.le
theorem invert : 0<determinant w.matrix := Gauge.positive h.hd _
theorem other_back : vel w.back (peg 1)=0 := by rw [back,SaddleForm.vel_left,h.other,act_zero]

theorem factor_back : Factored w.back (1/w.u) (-w.x/w.u) := by
  rw [back,matrix,Gauge.equiv h.hd]
  exact factor h.fact _

theorem weak : Weak w.back := by
  have hs : Sole w.back := by
    have hn := h.invert
    refine ⟨by rw [back,SaddleForm.vel_left,h.sole.1,act_zero],?_,?_⟩
    · rw [back,SaddleForm.det_left];exact mul_pos hn h.sole.2.1
    intro p hp hn'
    change p∈zeros (leftPair w.f w.matrix) at hp
    rw [left_zeros hn.ne'] at hp
    rw [back,SaddleForm.det_left];exact mul_neg_of_pos_of_neg hn (h.sole.2.2 p hp hn')
  have ht : tr w.back 0=0 := by
    rw [←trace_jac,back,jac_left,matrix,Gauge.mark,trace_jac,neg_mul,←rate,duration,div_mul_cancel₀ _ h.hz.ne']
    ring
  have hd : Focus (jac w.back 0) := by rw [Focus,trace_jac,determinant_jac,ht];linarith only [hs.2.1]
  have hu : 0<pace w.x w.u (jac w.back 0) := by
    rw [back,jac_left,matrix,boost,trace_jac,←rate]
    have hi : 0<H w.x w.u := by unfold H;linarith only [h.hd]
    linarith only [h.hz,mul_nonneg (mul_nonneg h.time hi.le) h.mark]
  have he := positive_entry h.hd hd hu
  have hi := left_regular h.invert.ne' h.inf
  have hf := factored_delta h.factor_back (definite h.hd) hi
  exact ⟨hs,ht,⟨hs.1,fun _ hp => pos_of_mul_pos_right (hd.sign hp) he.le⟩,
    infinity_regular hi hf.ne,(left_tag h.invert _).trans h.lead,ite_eq_right hf.not_gt⟩

theorem frame : 0<w.c ∧ 0<determinant w.raw ∧
    ∃ a b j d : ℝ,SecWeak.Gap a b j ∧ w.W=SecWeak.S a b j d := by
  obtain ⟨p,_,_,hp⟩ := h.weak.saddle
  have hn : peg 1≠0 := by simp [peg]
  rw [←(hp _ h.other_back).resolve_left hn] at hp
  exact SecWeak.framed_at h.weak hn h.other_back hp

theorem height_frame : 0<w.k := w.det_raw ▸ h.frame.2.1
theorem direct : 0<determinant w.A := det_inv_pos h.frame.2.1
theorem peg_frame : act w.A (peg 1)=peg 1 := by nth_rw 1 [←w.peg_raw];exact inv_act _ _ h.frame.2.1.ne'
theorem push : Pushes w.A 0 (w.c • w.back) w.W := change_spec _ _ _ h.direct.ne'

theorem conjug (t : ℝ) : SecPair.conjug w.A (L w.x w.u t)=L w.X w.Y (t/w.k) := by
  have hv := h.height_frame.ne'
  have he : compose (L w.x w.u t) w.raw=compose w.raw (L w.X w.Y (t/w.k)) := by
    rw [w.raw_eq]
    ext <;> simp [compose,act,L,X,Y] <;> field_simp <;> ring
  have hi : inv w.A=w.raw := by
    rw [←comp_id (inv w.A),←inv_comp w.raw h.frame.2.1.ne',←associate]
    change compose (compose (inv w.A) w.A) w.raw=w.raw
    rw [inv_comp _ h.direct.ne',id_comp]
  rw [SecPair.conjug,hi,associate,he,←associate,A,inv_comp _ h.frame.2.1.ne',id_comp]

end Valid
end Slice
end Chambers.SecPair
