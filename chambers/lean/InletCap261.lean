import InletWhite261
import InletInward261

/-! Strict displacement derivative on the positive-secant side. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
open Chambers.Sct.Inlet.Hit (Y)
variable {a:Sheet} {i c:ℝ}
def Wave (z:Steps):=z.1.Valid ∧ z.1.Inner ∧ 0<z.2 ∧ 0<z.1.σ z.2
theorem High.wave {z:Steps} (h:High z):Wave z:=⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
theorem Wave.pace (h:Wave (a,t)):0<a.pace:=mul_pos h.1.1.1 (add_pos one_pos
  (div_pos (sub_pos.mpr h.1.sorted.2.1) (sub_pos.mpr h.2.1.2.2)))
theorem in_knot (h:a.Inner) (hp:p∈a.strip):X p∈Ioo a.u a.v:=by
  have he:0<Y p:=(one_div_pos.mpr (one_pos.trans h.2.2)).trans hp.1
  have hh:=h.gaps hp
  exact ⟨(lt_div_iff₀ he).mpr (sub_pos.mp hh.1),(div_lt_iff₀ he).mpr (sub_neg.mp hh.2)⟩
theorem Sea.effort (h:a.Sea c i) (hh:Wave (a,t)) (hs:a.wk i=a.σ t)
    (hp:p∈a.strip) (hw:0<a.wall p):
    ContinuousAt (a.resp i c) p ∧ 0≤a.resp i c p ∧ (X p≠i → 0<a.resp i c p):=by
  have hi:=hh.2.1.1.trans h.2.1
  have hx:=in_knot hh.2.1 hp
  have hv:=sub_pos.mpr hx.2
  have he:0<Y p:=(one_div_pos.mpr (one_pos.trans hh.2.1.2.2)).trans hp.1
  have hz:0<a.knot p:=div_pos (mul_pos (hh.2.1.1.trans hx.1) hw) hv
  have hn:=h.bound hh.2.1.1 hz hx (hh.2.2.2.trans_eq hs.symm)
  have hd:0<a.ck i:=mul_pos (mul_pos two_pos (sq_pos_of_pos hi)) (sub_pos.mpr h.2.2.1)
  have ha:=mul_pos (mul_pos (div_pos hh.pace hd) (pow_pos he 4)) (sq_pos_of_pos hv)
  refine ⟨?_,mul_nonneg ha.le hn.1,fun h=>mul_pos ha (hn.2 h)⟩
  have ht:=he.ne'
  have hu:=hv.ne'
  have hc:Continuous Y:=by unfold Y;fun_prop
  have hc':ContinuousAt X p:=by unfold X;fun_prop
  unfold resp weight mk φ pk knot wall;fun_prop
theorem Wave.capward (h:Wave (a,t)) (hs:a.Sea c i) (he:a.wk i=a.σ t)
    (hw:t^2≤4*a.Δ) (hx:Hit.Root (a.F t) x):
    ∃b,fderiv ℝ Hit.D (a.F t,x) (a.oar t c,b)<0:=by
  obtain ⟨G,hG,hr⟩:=hx.orbit (a.mark _).1
  have hk:=(a.peg_polar hw hG hr).1
  have hv:((field (a.F t)).eval (peg x)).2=x:=by rw [field_eval,a.transverse];simp [peg]
  have hd:0<a.ck i:=mul_pos (mul_pos two_pos (sq_pos_of_pos (h.2.1.1.trans hs.2.1))) (sub_pos.mpr hs.2.2.1)
  refine ⟨a.sW i t (peg x)/x,Hit.descent hx.1 (a.mark _).1 hx.2 (hx.radius.trans_eq hv.symm) ?_⟩
  intro T z hz
  have hi (s:ℝ) (ht:s∈Icc 0 T):z s∈G:=hz.follows hG hr ht
  have hm (s:ℝ) (ht:s∈Icc 0 T):z s∈a.strip:=h.2.1.strip hG hk (hi s ht)
  have hp (s:ℝ) (ht:s∈Icc 0 T):=hs.effort h he (hm s ht) (h.2.1.wall h.2.2.2.ne' hG hk _ (hi s ht))
  refine ⟨a.sW i t ∘ z,a.resp i c ∘ z,?_,?_,?_,?_,fun s ht=>(hp s ht).2.1,?_⟩
  · rw [comp_apply,hz.start,hv,div_mul_cancel₀ _ hx.radius.ne']
  · simp only [comp_apply,hz.start,hz.stop]
  · intro s ht
    apply a.adjointW i c he hd.ne' h.2.1.2.2 _ (a.high hG hk _ (hi s ht)).ne' (in_knot h.2.1 (hm s ht)).2
    rw [←field_eval];exact hz.ode s ht
  · intro s ht;exact ((hp s ht).1.comp (hz.ode s ht).continuousAt).continuousWithinAt
  have h₀:(0:ℝ)∈Icc 0 T:=⟨le_rfl,hz.pos.le⟩
  refine ⟨0,h₀,(hp 0 h₀).2.2 ?_⟩
  have hk:X (z 0)=1:=by simp [X,hz.start,Y,peg]
  intro e
  rw [←e,hk,a.ak] at he
  have ht:0<t:=h.2.2.1
  linarith only [he,ht]
end Sheet
end Chambers.Sct.Inlet
