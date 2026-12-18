import BautinExtract261

/-! Rectangular coordinates on the order-three locus with
negative T. Only the angular double direction is removed. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
variable {q c w : ℝ}

def color (q w : ℝ) := -Real.sqrt
  ((3*q-1)*(1-q)*(1+2*q)^2/(5*((3*q-1)*(q+3)+w*(4-2*q)^2)))
def point (v : Plane) := pick v.1 (color v.1 v.2)

theorem Wide.gap_eq (h : Wide q c) : gap q c*(5*c^2*(4-2*q)^2)=(3*q-1)*energy q c := by
  have hq := h.positive
  have hk := sub_pos.mpr h.upper
  have hv := h.damping
  have hh : 0<4-2*q := by linarith [h.upper]
  rw [gap,h.toRange.theta]
  unfold energy
  generalize he : 4-2*q=y at hh ⊢
  field_simp;ring

theorem colored (hl : 1/3<q) (hr : q<1) (hw : 0<w) :
    Wide q (color q w) ∧ gap q (color q w)=w := by
  have hq : 0<q := by linarith
  have hk := sub_pos.mpr hr
  have hh : 0<4-2*q := by linarith
  have ha : 0<3*q-1 := by linarith
  have hv : 0<(3*q-1)*(1-q)*(1+2*q)^2/(5*((3*q-1)*(q+3)+w*(4-2*q)^2)) := by positivity
  let c := color q w
  have hc : c<0 := neg_neg_of_pos (Real.sqrt_pos.mpr hv)
  have he : c^2* (5*((3*q-1)*(q+3)+w*(4-2*q)^2))=(3*q-1)*(1-q)*(1+2*q)^2 := by
    rw [←eq_div_iff (by positivity)]
    unfold c color
    rw [neg_sq,Real.sq_sqrt hv.le]
  have hd : 0<5*c^2*(4-2*q)^2 := by have := hc.ne;positivity
  have hg : w*(5*c^2*(4-2*q)^2)=(3*q-1)*energy q c := by unfold energy;linarith only [he]
  have hu : Wide q c := wide_iff.mpr ⟨hl,hr,hc,(mul_pos_iff_of_pos_left ha).mp (hg ▸ mul_pos hw hd)⟩
  exact ⟨hu,mul_right_cancel₀ hd.ne' (hu.gap_eq.trans hg.symm)⟩

theorem Wide.colored (h : Wide q c) : color q (gap q c)=c := by
  have ha : 0<3*q-1 := by linarith [h.large]
  have hv := h.pos
  have hq := h.positive
  have he := h.gap_eq
  unfold energy at he
  have ht : (3*q-1)*(1-q)*(1+2*q)^2/(5*((3*q-1)*(q+3)+gap q c*(4-2*q)^2))=c^2 :=
    (div_eq_iff (by positivity)).mpr (by linarith only [he])
  rw [color,ht,Real.sqrt_sq_eq_abs,abs_of_neg h.wing,neg_neg]

theorem Wide.delta (h : Wide q c) :
    Chambers.delta (model (opposite q c))*(1+2*q)^2 = (1-q)^2*(1-4*gap q c) := by
  simp [Chambers.delta,model,Binary.delta]
  change ((1-q)^2+4*(1-q)^3*(opposite q c).C)*(1+2*q)^2=_
  linear_combination (1-q)^2*h.contrast

theorem Wide.good_iff (h : Wide q c) : good (model (opposite q c)) ↔ gap q c≠1/4 := by
  have hq := h.positive
  have hv := h.endneg
  have hd : LeadingRegular (model (opposite q c)) := by
    rintro ⟨x,y⟩ hn he
    have hh := congrArg Prod.fst he
    have hl := congrArg Prod.snd he
    simp [hom,model] at hh hl
    rcases hl with rfl|rfl
    · simp [hv.ne] at hh;exact hn (by simp [hh])
    simp [show (opposite q c).q=q from rfl,hq.ne'] at hh;exact hn (by simp [hh])
  have hn := h.delta
  have hk : 0<1-q := sub_pos.mpr h.upper
  constructor
  · intro hh he
    apply ((infinity_regular_iff _).mp hh.1).2
    rw [he] at hn
    apply (mul_eq_zero.mp (show Chambers.delta (model (opposite q c))*(1+2*q)^2=0 by linarith only [hn])).resolve_right
    positivity
  intro he
  refine ⟨(infinity_regular_iff _).mpr ⟨hd,?_⟩,fun x hx => (h.pure x hx).ne'⟩
  intro hh
  rw [hh,zero_mul] at hn
  exact he (by linarith only [(mul_eq_zero.mp hn.symm).resolve_left (pow_ne_zero _ hk.ne')])

theorem Wide.canonical (h : Wide q c) : pick q c∈BautinBands.canonical ↔ gap q c≠1/4 := by
  have hz : 0<(pick q c).2*BautinBands.T (pick q c).1 (pick q c).2 :=
    mul_pos_of_neg_of_neg h.outer.bneg h.outer.components.2.2
  rw [←Bautin.good_iff _ hz,←h.good_iff]
  constructor
  · intro hh
    exact push_good h.toRange.push (smul_good h.nz (push_good h.horizontal_push.inverse hh))
  intro hh
  have hv := smul_good (inv_ne_zero h.nz) (push_good h.toRange.push.inverse hh)
  apply push_good h.horizontal_push
  simpa [h.nz] using hv

theorem point_cont {v : Plane} (hq : 1/3<v.1) (hk : v.1<1) (hw : 0<v.2) :
    ContinuousAt point v := by
  have h₀ : 0<v.1 := by linarith
  have ha : 0<3*v.1-1 := by linarith
  have hd := sub_pos.mpr hk
  have h := (colored hq hk hw).1
  have hn := h.damping
  have hh := h.outer.rpos
  have hv := h.outer.spos
  have hc : ContinuousAt (fun w : Plane => color w.1 w.2) v := by
    unfold color;fun_prop (disch := positivity)
  have hr : ContinuousAt (fun w : Plane => rad w.1 (color w.1 w.2)) v := by
    unfold rad;fun_prop (disch := positivity)
  have hs : ContinuousAt (fun w : Plane => span w.1 (color w.1 w.2)) v := by
    unfold span;fun_prop (disch := positivity)
  unfold point pick basisPoint amp ind
  fun_prop (disch := positivity)
end Chambers.Bautin
