import SkiesHavenShift261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Chambers.Affine Trine
open Offset (Raw)
open FourCycles (Params)
namespace Deck
variable (v:Deck) (p:Params)
open Chart Wheel
variable {p}
theorem root_trace (h:Quay p):p.field.trace (root p p.A)=0:=by
  rw [root,p.trace_nullcline h.A.ne' h.range.2.2.2]
  simp [Params.h]
theorem edge_trace (hf:v.fit p) (h:Quay p) (hl:0<v.L p):tr (v.rf p) (v.edge p p.A)=0:=by
  rw [edge,(v.eigen hf h.A hl.ne' _).1,root_trace h,zero_mul]
theorem rigid (hl:0<v.L p) {x y:ℝ} (he:v.edge p x=v.edge p y):x=y:=by
  have hi:=congrArg (v.map p) he
  rw [edge,edge,v.direct_map hl.ne',v.direct_map hl.ne'] at hi
  exact mul_left_cancel₀ v.hs.ne' (congrArg Prod.snd hi)
theorem marks (hf:v.fit p) (ha:0<p.A) (hl:0<v.L p) {x:ℝ} (hx:x≠0) (hr:p.R x=0) (hd:0<p.field.det (root p x)):
    v.edge p x∈Chart.marks (v.rf p):=
  ⟨v.zero_rise hf ha hl.ne' (equilibrium hx hr),(v.eigen hf ha hl.ne' _).2.symm ▸ mul_pos hd (sq_pos_of_ne_zero v.clock.ne)⟩
theorem triad (hf:v.fit p) (h:Quay p) (hl:0<v.L p) (hu:v.left<0) (r:Coast.Row p) (he:r.d=p.A):
    Skies.Three (v.rf p) (v.edge p r.c) (v.edge p p.A) (v.edge p r.a):=by
  have hh:=v.form hl
  have hi: (v.rf p) 6≠0:=(v.key_one p).trans_ne one_ne_zero
  obtain ⟨ha,hc,hd⟩:=signs r h.C
  rw [he] at hd
  have hz:=r.low.trans neg_one_lt_zero
  have h₁:=v.marks hf h.A hl hz.ne r.ra ha
  have h₂:=v.marks hf h.A hl r.right.ne r.rc hc
  have h₃:=v.marks hf h.A hl h.A.ne' h.flat hd
  have hv:0<(v.map p (v.edge p p.A)).2:=by
    rw [edge,v.direct_map hl.ne'];exact mul_pos v.hs h.A
  have hA:=v.first_neg hl _ h₃.1 (v.edge_trace hf h hl) h₃.2 hv
  have ho:=v.center_high hf h hu ⟨r.left,r.right⟩
  have hn:v.X p r.a≠v.X p p.A:=by
    intro he
    have hg: v.edge p r.a=v.edge p p.A:=by
      rw [(hh.1.point h₁.1 hi).2,(hh.1.point h₃.1 hi).2]
      exact congrArg _ he
    exact (hz.trans h.A).ne (v.rigid hl hg)
  have he:v.X p p.A<v.X p r.a:=by
    rcases hn.lt_or_gt with hp|hp
    · exact (hA.not_gt (FourRoots.spread hh hi h₂ h₁ h₃ (v.dec_X h (r.ab.trans r.bc) r.right) hp).2).elim
    exact hp
  have he:0<v.X p r.a:=(FourRoots.spread hh hi h₂ h₃ h₁ ho he).2
  have hj:0<v.j p:=by unfold j z;linarith only [mul_lt_mul_of_pos_right v.narrow hl]
  exact ⟨v.k,mul_neg_of_neg_of_pos (neg_neg_of_pos hj) (mul_pos v.tilt hl),hi,h₂,h₃,h₁,ho,hA,he⟩
end Deck
end Chambers.Skies.Median.Haven