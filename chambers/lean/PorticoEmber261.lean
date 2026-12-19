import PorticoFlare261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Ascend.Basin (Mark Area code form Patch)
open FourCycles (Params)
open Bautin (model)
variable {m:Plane} {b:Params}
def UniqueFlat (g:Coeff) (m:Plane):=∀p,vel g p=0→tr g p=0→p=m
def DeepClosed (b:Params):=code b∈closure {v|Area (form v)}
lemma beta_ne (hb:b.saddleRange) (hm:0<m.2) (he:UniqueFlat (model b) m):b.β≠0:=by
  intro hz
  have hr:b.R (-1)=0:=(div_eq_zero_iff.mp hz).resolve_right (add_pos one_pos hb.1).ne'
  let z:Plane:=(b.xNull (-1),-1)
  have hi:vel (model b) z=0:=by
    rw [←Ascend.evalu,show z=(b.xNull (-1),-1) from rfl,b.field_nullcline (by norm_num),hr];rfl
  have ht:tr (model b) z=0:=by
    rw [←Ascend.trace,show z=(b.xNull (-1),-1) from rfl,b.trace_nullcline (by norm_num) hb.2.2.2]
    simp [Params.h]
  rw [←he z hi ht] at hm;norm_num [z] at hm
lemma DeepClosed.area (h:DeepClosed b) (hl:-(1/2)<b.q) (hr:b.q<0) (hc:0<b.C) (ha:0<b.A) (hb:b.β≠0):Area b:=by
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp h
  have hk:0<b.k:=by unfold Params.k;linarith only [hr]
  have hu:1+2*(code b).1.1≠0:=by change 1+2*b.q≠0;linarith only [hl]
  have hw:1-(code b).1.1≠0:=hk.ne'
  have hA:0<(code b).2.1:=ha
  have ht' : ContinuousAt (fun z:Patch => (form z).θ) (code b) := by
    simp only [Params.θ,Params.k,form];fun_prop (disch:=positivity)
  have hb':ContinuousAt (fun z:Patch => (form z).β) (code b):=by
    unfold Params.β Params.R;simp only [Params.xNull_eq,Params.t,form];fun_prop (disch:=positivity)
  have hf':ContinuousAt (fun z:Patch => (form z).f (form z).p) (code b):=by
    unfold Params.f Params.p;simp only [Params.k,form];fun_prop (disch:=positivity)
  have hi:0≤b.β:=ge_of_tendsto (hb'.tendsto.comp ht) (Eventually.of_forall fun n=>((hv n).theta.trans (hv n).back).le)
  have hp:b.p<1:=(div_lt_one (add_pos one_pos ha)).mpr (by linarith)
  have hf:0<b.f b.p:=div_pos (mul_pos (sub_pos.mpr hp) (by unfold Params.k;linarith only [hr,hp])) hk
  have hθ:b.β*b.f b.p≤b.θ:=le_of_tendsto_of_tendsto ((hb'.mul hf').tendsto.comp ht)
    (ht'.tendsto.comp ht) (Eventually.of_forall fun n=>(hv n).cut)
  exact Area.closed (q:=form ∘ v) ⟨hl,by linarith only [hr],hr.ne,hc.ne',
    (mul_pos (lt_of_le_of_ne hi hb.symm) hf).trans_le hθ⟩ ht (Eventually.of_forall hv)
variable {u:Offset.Raw} {M:Matrix2} {s:ℝ}
lemma Coal.deep (w:(Tests.chart u).Roots) (h:u.make∈closure {g|Coal g}):DeepClosed w.params:=by
  obtain ⟨hc,he⟩:=Quay.site_info w
  apply mem_closure_iff_frequently.mpr
  rw [←he]
  apply hc.tendsto.frequently
  refine (mem_closure_iff_frequently.mp h).mono ?_
  rintro _ ⟨v,rfl,w,_,hh⟩
  rw [(Quay.site_info w).2];exact hh
lemma UniqueFlat.advance (hf:UniqueFlat f m) (hs:s≠0) (hk:Pushes M v (s • f) g):
    UniqueFlat g (act M m+v):=by
  intro p hp ht
  let q:=act (inv M) (p-v)
  have he:act M q+v=p:=by unfold q;rw [act_inv _ _ hk.nonsingular,sub_add_cancel]
  have hz:=hk.forward q
  rw [he,hp,vel,smul_hom,←vel] at hz
  have ha:s • vel f q=0:=by rw [←inv_act M (s • vel f q) hk.nonsingular,←hz,act_zero]
  have hi:tr f q=0:=by
    rw [←he,(hk.eigenvalues q).1,smul_tr,mul_eq_zero] at ht
    exact ht.resolve_left hs
  rw [←he,hf q ((smul_eq_zero.mp ha).resolve_left hs) hi]
lemma Coal.mark (hc:u.make∈closure {g|Coal g}) (hq:-(1/2)<u.q) (hr:u.q<0) (hp:0<u.C) (hm:0<m.2)
    (hz:vel u.make m=0) (ht:tr u.make m=0) (hn:u.g≠0) (hk:UniqueFlat u.make m):
    ∃w:(Tests.chart u).Roots,0<w.change.scale ∧ act (Ascend.matrix w) m+0=Ascend.vertex w.params ∧ Mark w.params:=by
  obtain ⟨w,hs⟩:=Coal.roots hc hq hm hz ht hn
  have he:=Ascend.push_model w
  let b:=w.params
  let n:=act (Ascend.matrix w) m+0
  have hA:0<b.A:=div_pos w.hr w.hs
  have hb:b.saddleRange:=⟨hA,(show 0<1-u.q by linarith).ne',hr.ne,(show 0<1+2*u.q by linarith).ne'⟩
  have hv:0<n.2:=by unfold n;rw [Ascend.mat];exact Tests.Roots.mot w hm
  have hh:=beta_ne hb hv (hk.advance hs.ne' he)
  have ha:Area b:=(Coal.deep w hc).area hq hr (div_pos hp (sq_pos_of_ne_zero w.B_ne)) hA hh
  have hz:vel (model b) n=0:=Hinge.zero_push he (Hinge.zero_smul hz _)
  have ht:tr (model b) n=0:=((he.eigenvalues m).1).trans (by rw [smul_tr,ht,mul_zero])
  exact ⟨w,hs,ha.at_vertex ((Ascend.evalu ..).trans hz) hv ((Ascend.trace ..).trans ht)⟩
end Chambers.Portico
