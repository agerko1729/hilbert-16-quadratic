import SctCutPeg261

/-! Dual secant coordinates when the simple saddle
    lies between the two tangent barriers. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
variable (P : Base) (r : ℝ)

structure Far : Prop where
  a : 1<P.a
  b : P.b=P.a*r^2
  h : P.h=2*P.a*r
  positive : 0≤P.d
  d : P.d<P.h
  pos : 0<r
  off : P.b-P.d*r<1
  length : 0<reach P r

def center := P.d-P.a*r

variable {P r}

theorem Far.scores (h : Far P r) :
    bend P r<0 ∧ 1<2*load P r ∧ drift P r<0 := by
  have ha:=zero_lt_one.trans h.a
  have hb : 0<P.b := h.b.symm ▸ mul_pos ha (pow_pos h.pos _)
  refine ⟨div_neg_of_neg_of_pos (sub_neg.mpr h.off) h.length,?_,?_⟩
  · unfold load;rw [←mul_div_assoc]
    apply (lt_div_iff₀ h.length).mpr
    unfold reach;linarith only [mul_lt_mul_of_pos_left h.a h.pos,h.positive,mul_pos h.pos hb]
  apply div_neg_of_neg_of_pos _ h.length
  have he : r*P.h=2*P.b := by rw [h.h,h.b];ring
  unfold Base.mass;linarith only [mul_lt_mul_of_pos_left h.d h.pos,he,h.a]

theorem Far.cross_ne (h : Far P r) {p : Plane} (hp : p≠0) : cross P r p≠0 := by
  have hc : 0<scale P r := div_pos h.length (by positivity)
  intro he
  have h₁:= (mul_eq_zero.mp (show scale P r*(r*p.1+p.2)=0 from congrArg Prod.fst he)).resolve_left hc.ne'
  have h₂:= (mul_eq_zero.mp (show scale P r*(-p.1+r*p.2)=0 from congrArg Prod.snd he)).resolve_left hc.ne'
  apply hp
  have hh : 1+r^2≠0 := by positivity
  apply Prod.ext
  · change p.1=0;apply mul_left_cancel₀ hh;linear_combination r*h₁-h₂
  change p.2=0;apply mul_left_cancel₀ hh;linear_combination h₁+r*h₂

theorem Far.ramp (h : Far P r) (μ : ℝ) :
    v P (2*load P r-1+μ) (ramp P r 1 0)=ramp P r μ (drift P r) := by
  ext <;> simp only [v,Cut.ramp,scale,load,drift] <;>
    field_simp [h.length.ne'] <;> unfold reach Base.mass <;> rw [h.b] <;> ring

set_option maxHeartbeats 1200000 in
theorem Far.residual (h : Far P r) (μ f : ℝ) (p : Plane) :
    R P (Cut.ramp P r μ f) p=shape P r μ f (cross P r p) := by
  simp [R,shape,Cut.ramp,cross,Angle.along,Affine.perp,Base.W,hom,SecWeak.S]
  unfold scale bend drift load
  field_simp [h.length.ne']
  unfold reach Base.mass;rw [h.b,h.h];ring


theorem Far.between (h : Far P r) : lo P<center P r ∧ center P r<hi P := by
  obtain ⟨_,_,hl,hh,he,hf⟩:=colors (zero_lt_one.trans h.a)
  have hx : (center P r-lo P)*(center P r-hi P)=P.a*(P.b-P.d*r-1) := by
    unfold center
    linear_combination (P.a*r-P.d)*he+hf-P.a*h.b
  have hv:=hx.trans_lt (mul_neg_of_pos_of_neg (zero_lt_one.trans h.a) (sub_neg.mpr h.off))
  rcases mul_neg_iff.mp hv with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact ⟨sub_pos.mp h₁,sub_neg.mp h₂⟩
  linarith only [h₁,h₂,hl,hh]

theorem Far.chord (h : Far P r) (p : Plane) :
    (cross P r p).1+bend P r*(cross P r p).2=p.1-center P r*p.2 := by
  unfold cross bend scale center;dsimp only
  field_simp [h.length.ne']
  unfold reach;rw [h.b];ring

theorem Far.balance (h : Far P r) (hd : P.d=0) :
    (1-load P r)*drift P r+(1-2*load P r)*bend P r=0 := by
  unfold load drift bend
  field_simp [h.length.ne']
  unfold reach Base.mass; rw [hd,h.b];ring

theorem intercept (P : Base) (r μ f : ℝ) (p : Plane) :
    Dulac.V (ramp P r μ f) p=1-μ*(cross P r p).1+f*(cross P r p).2 := by
  unfold Dulac.V ramp cross Angle.along;ring

theorem reach_eq (hb : P.b=P.a*r^2) (hh : P.h=2*P.a*r)
    (hw : P.k=P.w) (hc : P.cubic P.z=0) (ha : 0<P.a) (hz : 0<P.z)
    (hr : 0<r) (hu : P.d<2*P.z) : 0<reach P r := by
  obtain ⟨hd,he⟩:=patch_eq ha hb hh hc hw
  let z:=P.z
  have ht : (2*z-(patch z r).d)*den z r=2*(z-r)*(r*z+1) := by
    simp only [patch,Base.d];field_simp [show den z r≠0 from hd.ne']
    unfold den num;ring
  have hi : reach (patch z r) r*den z r=(z-r)^2*(r*z^2-r+2*z) := by
    simp only [reach,patch,Base.d,Base.a];field_simp [show den z r≠0 from hd.ne']
    unfold den num;ring
  change patch z r=P at he
  rw [he] at ht hi
  have hk : 0<2*(z-r) := pos_of_mul_pos_left (ht ▸ mul_pos (sub_pos.mpr hu) hd)
    (show 0≤r*z+1 by have : 0<z:=hz;positivity)
  apply pos_of_mul_pos_left _ hd.le
  rw [hi]
  exact mul_pos (pow_pos (by linarith only [hk]) _) (by linarith only [hk,hr,mul_nonneg hr.le (sq_nonneg z)])

end Chambers.Sct.Cut

namespace Chambers.SecWeak.Contact.Motion
open Sct.Cut
theorem Collision.far {m : Motion} {s : ℝ} (h : m.Collision s) (hs : m.B (-s)-m.D (-s)*m.tilt s<1) :
    Far (m.edge s) (m.tilt s) := by
  obtain ⟨ha,hb,hh⟩:=h.angle
  have he:=h.other
  change m.D (-s)-2*m.T (-s)<0 at he
  refine ⟨h.high,hb,hh,h.trace,?_,ha,hs,reach_eq hb hh (m.edge_wall s).2 (m.edge_wall s).1
    (zero_lt_one.trans h.high) h.slope ha (sub_neg.mp he)⟩
  change m.D (-s)<m.H (-s)
  unfold H
  linarith only [mul_neg_of_neg_of_pos h.other (pow_pos h.slope 2)]
end Chambers.SecWeak.Contact.Motion