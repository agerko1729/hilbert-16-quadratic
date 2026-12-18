import SctThreshold261
import SctRows261

/-! Every marked sink in the positive rectangular sector
    has a reversed shear representative of negative
    slope. The horizontal index is preserved exactly. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Chambers.Affine
open Node.Elliptic (Sole)
open Perturb (coefficients)
variable {f : Coeff} {c : RChart} {u : Plane} {A : Matrix2}

theorem View.Valid.reverseLive {r : View} (h : r.Valid) (ht : tr r.f 0<0)
    (hf : (tr r.f 0)^2<4*det r.f 0) : -r.t∈Ioo 0 (r.out.op.stop 0) := by
  have hr := h.strong.eigenvalues 0
  rw [act_zero,add_zero,smul_tr,smul_det] at hr
  have he := r.out.test 0 r.t
  rw [hr.1,hr.2] at he
  refine ⟨neg_pos.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos ht h.mark)
    (sq_pos_of_pos h.top)) h.frame.2.1),?_⟩
  rw [r.out.op_stop]
  apply (lt_div_iff₀ (h.valid.length 0)).mpr
  nlinarith only [he,mul_pos (sq_pos_of_pos h.frame.1) (sub_pos.mpr hf)]

theorem Range.backward (hc : Range c) (hy : 0<u.2) (hp : Pushes A u (reverse f) (coefficients c.field))
    (hd : 0<determinant A) (hf : f∈U) (hs : Sole f) (ho : occupied f 0) (ht : 0<tr f 0) :
    ∃ P : Base, ∃ t∈Ioo 0 (P.stop 0), P.Loose ∧ P.z<0 ∧ P.index=c.q ∧
      JoinedIn U f (P.F 0 t) ∧ sizes f 0=sizes (P.F 0 t) 0 := by
  have hu := (reverse_good f).mpr hf
  have hi : ¬badInfinity (reverse f) := fun he => hc.form.infty.1 (hp.infinity he)
  have hh := (Node.Elliptic.direct_tags hp hi hd).1
  obtain ⟨_,_,_,hv⟩ := hc.form.tags.resolve_right (by rw [←coeff];exact fun h => hc.small.not_gt h.1)
  have hs := sole_reverse hs
  have ho : occupied (reverse f) 0 := occupied_iff.mpr (by rw [reverse_sizes];exact occupied_iff.mp ho)
  obtain ⟨r,h,hg⟩ := hc.view hy hp hs ho hi (hh.trans hv)
  have he := hg.eigenvalues 0
  rw [act_zero,add_zero] at he
  have hz := h.reverseLive (by rw [he.1,reverse_tr];exact neg_neg_of_pos ht) (by
    rw [he.1,he.2];exact (occupied_focus ho).2)
  have hj := hg.joined hd hu
  have hj := hj.trans (joined_scale hj.target_mem h.frame.1)
  have hj := hj.trans (h.strong.joined (det_inv_pos h.frame.2.1) hj.target_mem)
  have hj := reverse_joins hj
  rw [reverse_twice,←Base.op_shear] at hj
  refine ⟨r.out.op,-r.t,hz,h.valid.loose.op,neg_neg_of_pos h.valid.pos,?_,hj,?_⟩
  · have hr := hg.unique (reframe hp hs.1)
    rw [Base.index,Base.op_w,Base.op_k,h.roots.2.1,h.roots.2.2,hr]
    change r.c*r.width*c.q/(r.c*r.width*1)=c.q
    rw [mul_one,mul_div_cancel_left₀ _ (mul_pos h.frame.1 h.wide).ne']
  rw [r.out.op_shear,reverse_sizes,←reverse_sizes f,hg.sizes_eq 0,act_zero,add_zero,
    sizes_scale h.frame.1.ne',h.strong.sizes_eq 0,act_zero,add_zero]

def Base.backCarry (P : Base) (f : Coeff) := P.Loose ∧ P.z<0 ∧
  ∃ t∈Ioo 0 (P.stop 0), JoinedIn U f (P.F 0 t) ∧ sizes f 0=sizes (P.F 0 t) 0

theorem backward (h : Positive (reverse f)) (hf : f∈U) (hs : Node.Source f 0) (ho : occupied f 0) :
    ∃ P : Base, P.backCarry f := by
  obtain ⟨_,_,_,hd,hp,hc,hy⟩ := h
  obtain ⟨P,t,ht,v,hz,_,hj,he⟩ := hc.backward hy hp hd hf ⟨hs.1,hs.2.1,hs.2.2.2⟩ ho hs.2.2.1
  exact ⟨P,v,hz,t,ht,hj,he⟩

theorem Base.backCarry.standard {P : Base} (h : P.backCarry f) (hv : P.op.openBack)
    (ho : (field f).cycles.encard=1) (hr : P.first<0 ∨ P.resonanceFree) : Base.negativeAccess f := by
  obtain ⟨v,hz,t,ht,hj,_⟩ := h
  exact v.standard hz ht hv hj ho hr

end Chambers.Sct
