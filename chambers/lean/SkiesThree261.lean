import SkiesMixed261

/-! The extreme signed test persists at nearby simple marked
zeros in a rectangular chart. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Skies Wheel Chart FourRoots
variable {w : Data} {a : ℝ}

theorem Roots.scale (h : w.Roots) (ha : a ≠ 0) : Pushes ((1,0),(0,a)) 0 w.f (w.F a) := by
  refine ⟨by simp [determinant,wedge,ha],?_⟩
  intro q
  unfold f F
  rw [(h.shape ha).rectangle,h.one.rectangle]
  ext <;> simp [pairH,ext_apply,act,hom,rect,row,Row.data,Duet.Hyper.Data.c,
    Duet.Hyper.Data.e,Duet.Hyper.Data.j,Duet.Hyper.Data.d,ha] <;> field_simp


theorem Roots.marked (h : w.Roots) :
    w.p∈marks w.f ∧ w.q∈marks w.f ∧ w.r∈marks w.f := by
  have hh (p : Plane) : det w.f p=det (w.row 1).base p := Tilt.index _ _ _
  exact ⟨⟨h.zn.1,(hh _).symm ▸ h.one.marks.1.2⟩,⟨h.zn.2.1,(hh _).symm ▸ h.one.marks.2.1.2⟩,
    ⟨h.zn.2.2,(hh _).symm ▸ h.one.marks.2.2.1.2⟩⟩

def castRow (b : Row) (t : ℝ) : Data :=
  ⟨b.k,-b.x,-b.u,-b.y,b.v,b.a*t-b.T b.x⟩

theorem cast_roots (b : Row) (t : ℝ) (h : b.Shape) : (castRow b t).Roots :=
  ⟨h.high,neg_lt_neg h.h₁,neg_lt_neg h.h₂,neg_pos.mpr h.h₃,h.h₄⟩
theorem cast_id (b : Row) (t : ℝ) : (castRow b t).row b.a=b := by simp [castRow,row]
theorem cast_m (b : Row) (t : ℝ) : (castRow b t).m=b.a*t := by unfold m N castRow Row.T;ring
theorem cast_field (b : Row) (t : ℝ) (h : b.a≠0) : (castRow b t).F b.a=b.form t := by
  rw [F,cast_id,cast_m,mul_div_cancel_left₀ _ h]

theorem scale_p (w : Data) (a : ℝ) : act ((1,0),(0,a)) w.p + 0 = (w.row a).p := by
  ext <;> simp [act,p,row,Row.p,pt,div_eq_mul_inv]
theorem scale_q (w : Data) (a : ℝ) : act ((1,0),(0,a)) w.q + 0 = (w.row a).q := by
  ext <;> simp [act,q,row,Row.q,pt,div_eq_mul_inv]
theorem scale_r (w : Data) (a : ℝ) : act ((1,0),(0,a)) w.r + 0 = (w.row a).r := by
  ext <;> simp [act,r,row,Row.r,pt,div_eq_mul_inv]

end Chambers.Trine.Data

namespace Chambers.Skies
open Chambers.Affine Wheel Chart Trine.Data
variable {f g : Coeff} {p q r : Plane}

theorem signed_forward {M : Matrix2} {u : Plane} {s : ℝ} (a : Pushes M u f g)
    (h : Tests.Signed (field f) p s) : Tests.Signed (field g) (act M p+u) s := by
  apply signed_push a.inverse
  simpa [act_add,inv_act _ _ a.nonsingular,add_assoc] using h

structure Three (f : Coeff) (p q r : Plane) : Prop where
  k : 1 < f 3
  high : f 5<0
  angle : f 6 ≠ 0
  first : p∈marks f
  second : q∈marks f
  third : r∈marks f
  order : p.1<q.1
  neg : q.1<0
  pos : 0<r.1

theorem three {w : Trine.Data} (h : w.Roots) : Three w.f w.p w.q w.r :=
  ⟨h.k_id.symm ▸ h.k,h.cp,(w.param 1).trans_ne one_ne_zero,h.marked.1,h.marked.2.1,h.marked.2.2,
    neg_lt_neg (h.hB.trans h.hA),neg_neg_of_pos h.hC,h.v⟩

theorem Three.test (h : Three f p q r) (ha : Rect f) :
    Tests.Signed (field f) p (-1) ∧ Tests.Signed (field f) r 1 := by
  obtain ⟨b,hb,_,hp,_,hr,hf⟩ := FourRoots.extract ⟨ha,.inr ⟨h.k,h.high⟩⟩ h.angle h.k
    h.first h.second h.third h.order h.neg h.pos
  let w := castRow b (f 4)
  have hw : w.Roots := cast_roots _ _ hb
  have hm := hw.scale hb.angle
  have he : w.F b.a=f := (cast_field b (f 4) hb.angle).trans hf
  rw [he] at hm
  have hv : w.row b.a=b := cast_id _ _
  have h₁ := signed_forward hm hw.signed_west
  have h₂ := signed_forward hm hw.signed_east
  rw [scale_p,hv,hp] at h₁
  rw [scale_r,hv,hr] at h₂
  exact ⟨h₁,h₂⟩

end Chambers.Skies
