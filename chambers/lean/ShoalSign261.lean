import ShoalAccess261

/-! Time reversal separates the low-index sink range from
    the source range in the four-equilibrium sector. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open Chambers.Affine
variable {r:Row} {q:RChart}
def Four (x:Row):=angularTag x.val=3 ∧ leadingTag x.val=0 ∧ Two x.val
def SourceSide (x:Row):=Positive (reflect x)
def SinkSide (x:Row):=Positive (-x.val)
theorem face_of (h:Range q) (hz:q.field.eval m=0) (hy:0<m.2):Sct.Face (frame q m):=by
  have he:=congrArg Prod.snd hz
  simp [FourCycles.Perko.Chart.field,FourCycles.Field.eval,FourCycles.Poly.eval] at he
  have hx:m.1<0:=by apply neg_of_mul_neg_left _ hy.le;linarith only [he,h.base]
  apply horizontal (by simp [frame,vel,hom]) rfl one_pos h.pos h.small hy h.top
  · simpa [frame] using h.top
  simpa [frame] using hx
theorem sector_of (h:Positive f) (he:vel f 0=0):Sct.Sector f:=by
  obtain ⟨A,u,c,hd,hp,hr,hy⟩:=h
  exact ⟨A,_,hd,reframe hp he,face_of hr (center hp he).1 hy⟩
theorem access (h:Positive f) (hu:f∈U) (hs:Two f) (hz:vel f 0=0) (ht:tr f 0<0) (hm:1<(sizes f 0).2):RouteTo f:=by
  obtain ⟨A,g,hd,hp,hc⟩:=sector_of h hz
  have hj:=hp.joined hd hu
  have hz':vel g 0=0:=by simpa [act_zero,hz] using hp.forward 0
  have ht':tr g 0<0:=by simpa only [act_zero,add_zero] using (hp.eigenvalues 0).1.trans_lt ht
  have hm':1<(sizes g 0).2:=by simpa [act_zero] using hm.trans_eq (congrArg Prod.snd (hp.sizes_eq 0))
  exact (enter hc hj.target_mem (hs.along hj) hz' ht' hm').pull hj
theorem Two.neg (h:Two f):Two (-f):=by
  have he:Zeros.saddles (-f)=Zeros.saddles f:=by
    ext m
    simp only [Zeros.saddles,zeros,mem_ofPred_eq,←neg_one_smul ℝ f,smul_det,vel,smul_hom]
    simp
  rwa [Two,he]
theorem Four.tags (h:Four r):angularTag (reflect r.val)=3 ∧ leadingTag (reflect r.val)=0:=by
  have he:=SecWeak.profile_flip r.val
  refine ⟨(congrArg Prod.fst he).trans h.1,?_⟩
  have ht:=congrArg Prod.snd he
  change Zeros.counts (reflect r.val)=Zeros.counts r.val at ht
  have hs:=(Zeros.profile_index ((reflect_U _).mpr r.2.1)).2
  have hr:=(Zeros.profile_index r.2.1).2
  unfold Zeros.counts at ht
  rw [←hs]
  simp only [Prod.mk.injEq] at ht
  rw [ht.1,ht.2.1,ht.2.2,hr,h.2.1]
theorem Four.sides (h:Four r) (hn:1<(sizes r 0).2):SourceSide r ∨ SinkSide r:=by
  have hf:reflect r.val∈U:=(reflect_U _).mpr r.2.1
  have hr:=SecWeak.rotor_flip r.2.2.2.1.1 r.2.2.2.2.1
  have hv:1<(field (reflect r.val)).cycles.encard:=by
    change 1<(sizes (reflect r.val) 0).1
    rw [←flipY_zero,←sizes_reflect,r.2.2.2.2.2.2]
    exact hn
  simpa only [SourceSide,SinkSide,reverse,reflect_neg,reflect_twice] using Sct.sides hf hr h.tags.1 h.tags.2 hv
theorem SinkSide.reach (h:SinkSide r) (hf:Four r) (hn:1<(sizes r 0).2):RouteTo (-r.val):=by
  apply access h ((neg_U _).mpr r.2.1) hf.2.2.neg
  · rw [←neg_one_smul ℝ r.val,vel,smul_hom,←vel,r.2.2.2.1.1,smul_zero]
  · rw [←neg_one_smul ℝ r.val,smul_tr,r.2.2.2.1.2];norm_num
  rwa [←sizes_neg]

end Chambers.Sct.Jump.Shoal
