import RockSteady261
import RockCover261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
open Chambers.Affine (act)
variable {s:ℝ}
theorem Roof.tag (h:Roof p m) (hc:0<p.C) (hs:s^2=1):leadingTag (source p m s)= -2:=by
  apply Binary.negdef_iff.mpr
  intro x y hv
  have hd:p.q*x^2-p.C*y^2<0:=by
    rcases hv with hx|hy
    · exact sub_neg.mpr ((mul_neg_of_neg_of_pos h.right (sq_pos_of_ne_zero hx)).trans_le (mul_nonneg hc.le (sq_nonneg y)))
    exact sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg h.right.le (sq_nonneg x)).trans_lt (mul_pos hc (sq_pos_of_ne_zero hy)))
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> simp [Binary.halfJac,source] <;> linarith only [hd]
theorem eigen (hs:s^2=1):tr (source p m s) 0=s*tr p.make m ∧ det (source p m s) 0=det p.make m:=by
  rcases sq_eq_one_iff.mp hs with rfl|rfl <;> constructor <;> simp [source,tr,det,Raw.make] <;> ring
theorem Roof.lock (h:Roof p m) (hc:0<p.C) (hs:s^2=1) (ht:0<s*tr p.make m)
    (hn:¬neutral p.make) (ha:2≤((field p.make).nest m).encard):p.make∈U:=by
  let f:=source p m s
  have hz:s≠0:=by rintro rfl;norm_num at hs
  have he:=centered (p:=p) (m:=m) hs
  have hx:((field f).nest 0).encard=2:=by
    have hh:Affine.sizes f 0=Affine.sizes p.make (act (linear s) 0+m):=
      (Affine.sizes_scale hz _ _).trans (he.sizes_eq 0)
    rw [Affine.act_zero,zero_add] at hh
    exact (congrArg Prod.snd hh).trans (le_antisymm h.ceiling ha)
  have hg:(0:Plane)∈(field f).good:=(disk_marks _).subset_good (Corners.positive_mark (n:=2) hx (by decide))
  have hr:Corners.Room f 0:=⟨h.tag hc hs,(field_eval ..).symm.trans hg.1,(good_det hg).trans_eq (field_det ..)⟩
  have hv:0<tr f 0:=(eigen hs).1.symm ▸ ht
  have hb:Wheel.Rotor f:=by
    have hf:Node.Focus (Affine.jac f 0):=by
      rw [Node.Focus,Affine.trace_jac,Affine.determinant_jac,←field_trace,←field_det];exact hg.2
    refine ⟨hr.zero,fun u hu=>pos_of_mul_pos_right (hf.sign hu) ?_⟩
    simpa [Affine.jac,f,source] using h.high.le
  have hu:¬neutral f:=fun hk=>hn (he.orbital.carry_neutral (Bautin.neutral_scale hz hk))
  have hh:(field f).T (1,0)=0:=by simp [field,f,source,Field.T,Field.quad,Poly.quad,Poly.eval]
  obtain ⟨t⟩:=grip hg hh ((field_trace ..).trans_gt hv) hu hx
  have hk:=shield hr hb t (h.bound hs)
  have hf:f∈U:=(regular_iff _).mpr (fun e=>e.elim (hr.nobad hv.ne') (fun e=>e.elim hr.inf (fun e=>e.elim hu hk)))
  exact he.regular.mpr ((scale_U hz _).mpr hf)
theorem Roof.live (h:Roof p m) (hc:0<p.C) (ht:tr p.make m≠0)
    (hn:¬neutral p.make) (ha:2≤((field p.make).nest m).encard):p.make∈U:=by
  rcases ht.lt_or_gt with ht|ht
  · exact h.lock hc (s:= -1) (by norm_num) (by simpa using ht) hn ha
  exact h.lock hc (s:=1) (by norm_num) (by simpa using ht) hn ha
end Chambers.Rock