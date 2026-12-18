import StrandRatio261

/-! The two exit points extend continuously
    to a saddle launch by their section
    endpoints. The comparison is uniform. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine
namespace Fan
open March (Strip go)
variable {u v:Site} {x:Plane} {κ N y:ℝ} (b:Fan u)
variable {l:ℝ}
def base (l:ℝ) (w:Trace):Plane:=(b.left (w.1,l)+w.2,l)
def apex (l:ℝ) (w:Trace):Plane:=(b.right (w.1,l)-w.2,l)
def centerAt (w:Trace):Plane:=
  let y:=w.1.2.2-w.2
  ((b.left (w.1,y)+b.right (w.1,y))/2,y)
variable {b}
namespace Band
variable (h:b.Band κ N v l)
include h
theorem bvalue:b.Values κ N (v,l):=h.all _ (left_mem_Icc.mpr h.high.le)
theorem smooth_base : AnalyticAt ℝ (b.base l) (v,0):=by
  have hc:AnalyticAt ℝ (fun z:Trace=>(z.1,l)) (v,0):=analyticAt_fst.prod analyticAt_const
  exact ((h.bvalue.left.comp (f:=fun z:Trace=>(z.1,l)) (x:=(v,0)) hc).add analyticAt_snd).prod analyticAt_const
theorem smooth_apex : AnalyticAt ℝ (b.apex l) (v,0):=by
  have hc:AnalyticAt ℝ (fun z:Trace=>(z.1,l)) (v,0):=analyticAt_fst.prod analyticAt_const
  exact ((h.bvalue.right.comp (f:=fun z:Trace=>(z.1,l)) (x:=(v,0)) hc).sub analyticAt_snd).prod analyticAt_const
theorem width_pos:0<b.W v l:=sub_pos.mpr (h.bvalue.apart h.high)
theorem width_reg:ContinuousAt (fun w=>b.W w l) v:=by
  exact (h.bvalue.right.continuousAt.sub h.bvalue.left.continuousAt).comp (f:=fun w:Site=>(w,l)) (x:=v)
    (continuousAt_id.prodMk continuousAt_const)
theorem middle {δ:ℝ} (hδ:0<δ) (ha:l<v.2.2-δ):b.centerAt (v,δ)∈b.slot v l:=by
  have hy:=sub_lt_self v.2.2 hδ
  have hs:=(h.all _ ⟨ha.le,hy.le⟩).apart hy
  change (_∈Ioo l v.2.2) ∧ (_∈Ioo (b.left (v,v.2.2-δ)) (b.right (v,v.2.2-δ)))
  exact ⟨⟨ha,hy⟩,by dsimp [centerAt];constructor <;> linarith only [hs]⟩
theorem middle_zero:b.centerAt (v,0)=v.2:=by simp [centerAt,h.center.1,h.center.2]
theorem middle_reg {δ:ℝ} (ht:v.2.2-δ∈Icc l v.2.2):ContinuousAt b.centerAt (v,δ):=by
  have hh:=h.all _ ht
  have hs:ContinuousAt (fun z:Trace=>(z.1,z.1.2.2-z.2)) (v,δ):=by fun_prop
  have he:ContinuousAt (fun z:Trace=>b.left (z.1,z.1.2.2-z.2)+b.right (z.1,z.1.2.2-z.2)) (v,δ):=
    (hh.left.continuousAt.add hh.right.continuousAt).comp (f:=fun z:Trace=>(z.1,z.1.2.2-z.2)) (x:=(v,δ)) hs
  exact (he.div_const 2).prodMk hs.snd
theorem gaps {x:Plane} (ht:x.2∈Icc l v.2.2):ContinuousAt b.d (v,x) ∧ ContinuousAt b.e (v,x):=by
  have ht:=h.all _ ht
  have hh:ContinuousAt (fun z:Spot=>(z.1,z.2.2)) (v,x):=by fun_prop
  exact ⟨continuousAt_snd.fst.sub (ht.left.continuousAt.comp (f:=fun z:Spot=>(z.1,z.2.2)) (x:=(v,x)) hh),
    (ht.right.continuousAt.comp (f:=fun z:Spot=>(z.1,z.2.2)) (x:=(v,x)) hh).sub continuousAt_snd.fst⟩
theorem zeros:b.d (v,v.2)=0 ∧ b.e (v,v.2)=0:=by simp [d,e,h.center.1,h.center.2]
theorem compare_near (M:ℝ):∀ᶠ w:Spot in 𝓝 (v,v.2),b.Band κ N w.1 l → w.2∈b.slot w.1 l →
    M*b.inD κ N w.1 l w.2<b.outD κ N w.1 l w.2:=by
  have ht:ContinuousAt (fun z:Spot=>(z.1.1,z.2)) (v,v.2):=by fun_prop
  have hg:=h.gaps (x:=v.2) (right_mem_Icc.mpr h.high.le)
  have he:ContinuousAt (fun z:Spot=>2*b.e z) (v,v.2):=continuousAt_const.mul hg.2
  have hw:ContinuousAt (fun z:Spot=>b.W z.1 l) (v,v.2):=h.width_reg.comp (f:=Prod.fst) (x:=(v,v.2)) continuousAt_fst
  filter_upwards [ht.eventually (March.Strip.slow h.eq h.high (2*M/κ)),
    he.eventually_lt hw (by simp only [h.zeros.2,mul_zero];exact h.width_pos)] with z ht he hh hx
  exact hh.compare hx (ht (b.send κ N z.1 l) rfl (hh.op hx)).le he.le

theorem exits (hx:x∈b.slot v l):b.os κ N v l x=b.base l (v,b.outD κ N v l x) ∧
    b.is' κ N v l x=b.apex l (v,b.inD κ N v l x):=by
  have hp:(b.os κ N v l x).2=l:=(h.op hx).level
  have hi:(b.is' κ N v l x).2=l:=(h.ip hx).level
  constructor
  · refine Prod.ext ?_ hp
    simp [base,outD,d,hp]
  refine Prod.ext ?_ hi
  simp [apex,inD,e,hi]
end Band
end Fan
end Chambers.Strand