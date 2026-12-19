import QuayOrdered261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)

structure Band (a:Site→Plane) (v:Site) (l r:ℝ):Prop where
  eval:(decode v).field.eval (a v)=0
  up:0<(a v).2
  sink:(decode v).field.trace (a v)<0
  ret:Sct.Jump.window a v l r
  left: D a (l,v)<0
theorem Band.stays (w:Band a v l r) (hl:l≤r) (h:Peak v a):∀ᶠ q in 𝓝 v,Band a q l r:=by
  have ht:tr (F v) (a v)<0:=(Ascend.trace ..).symm.trans_lt w.sink
  have hc:=Zeros.tr_continuous.continuousAt.comp (h.works.prodMk h.smooth.continuousAt)
  filter_upwards [h.pin.trueAt,h.smooth.continuousAt.snd.eventually_const_lt w.up,hc.eventually_lt_const ht,
    h.window w.ret,(h.ca (w.ret l ⟨le_rfl,hl⟩)).eventually_lt_const w.left] with q he hu hs hr hl
  exact ⟨he,hu,(Ascend.trace ..).trans_lt hs,hr,hl⟩
theorem Band.cross (w:Band a v l r) (hx:l≤x) (hy:y≤r) (hxy:x<y)
    (hs:(D a (x,v)<0 ∧ 0<D a (y,v)) ∨ (0<D a (x,v) ∧ D a (y,v)<0)):∃ z∈Ioo x y,Hit a v z:=by
  have hr:Sct.Jump.window a v x y:=fun t ht=>w.ret _ ⟨hx.trans ht.1,ht.2.trans hy⟩
  have hc:ContinuousOn (scalar a v) (Icc x y):=fun t ht=>
    (((hr _ ht).regular w.eval).1.sub analyticAt_id).continuousAt.continuousWithinAt
  have hj:0∈scalar a v '' Icc x y:=hs.elim (fun h=>intermediate_value_Icc hxy.le hc ⟨h.1.le,h.2.le⟩)
    (fun h=>intermediate_value_Icc' hxy.le hc ⟨h.2.le,h.1.le⟩)
  obtain ⟨z,hz,he⟩:=hj
  have hx':D a (x,v)≠0:=hs.elim (fun h=>h.1.ne) (fun h=>h.1.ne')
  have hy':D a (y,v)≠0:=hs.elim (fun h=>h.2.ne') (fun h=>h.2.ne)
  exact ⟨z,⟨hz.1.lt_of_ne (fun e=>hx' (e.symm ▸ he)),hz.2.lt_of_ne (fun e=>hy' (e ▸ he))⟩,
    w.eval,w.up,hr z hz,sub_eq_zero.mp he⟩
theorem Band.alternate (w:Band a v l r) (hl:l<x) (hx:x<y) (hy:y<z) (hz:z<t) (ht:t≤r)
    (h₁:0<D a (x,v)) (h₂:D a (y,v)<0) (h₃:0<D a (z,v)) (h₄:D a (t,v)<0):False:=by
  have R:Curl (decode v) (a v) l x t:=⟨w.eval,w.up,w.sink,hl,hx.trans (hy.trans hz),
    fun _ hs=>w.ret _ ⟨hs.1,hs.2.trans ht⟩,w.left,h₁,h₄⟩
  obtain ⟨_,hv,u⟩:=w.cross le_rfl (by linarith) hl (.inl ⟨w.left,h₁⟩)
  obtain ⟨_,hi,i⟩:=w.cross hl.le (by linarith) hx (.inr ⟨h₁,h₂⟩)
  obtain ⟨_,hj,j⟩:=w.cross (by linarith) (by linarith) hy (.inl ⟨h₂,h₃⟩)
  obtain ⟨_,hk,k⟩:=w.cross (by linarith) ht hz (.inr ⟨h₃,h₄⟩)
  exact R.no_four u i j k (hv.2.trans hi.1) (hi.2.trans hj.1) (hj.2.trans hk.1)
namespace Strong
theorem prior {P:ℝ→Prop} (h:l<x) (ht:∀ᶠ y in 𝓝[<] x,P y):∃ y∈Ioo l x,P y:=
  ((show ∀ᶠ t in 𝓝[<] x,t∈Ioo l x from Ioo_mem_nhdsLT h).and ht).exists
theorem later {P:ℝ→Prop} (h:x<r) (ht:∀ᶠ y in 𝓝[>] x,P y):∃ y∈Ioo x r,P y:=
  ((show ∀ᶠ t in 𝓝[>] x,t∈Ioo x r from Ioo_mem_nhdsGT h).and ht).exists
theorem signs (k:Peak v a) (hx:Critical a v x):
    (∀ᶠ t in 𝓝[<] x,0<D a (t,v)) ∨ (∀ᶠ t in 𝓝[>] x,D a (t,v)<0) ∨ iteratedDeriv 2 (scalar a v) x=0:=by
  have hv:scalar a v x=0:=sub_eq_zero.mpr hx.1.fix
  have hd:deriv (scalar a v) x=0:=(k.convert.mp hx).flat
  have hc:ContinuousAt (scalar a v) x:=((hx.1.ray.regular k.eval).1.sub analyticAt_id).continuousAt
  rcases lt_trichotomy 0 (deriv (deriv (scalar a v)) x) with h|h|h
  · exact .inl (min_signs hc hv hd h).1
  · right;right;simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using h.symm
  exact .inr (.inl (max_signs hc hv hd h).2)
end Strong
end Chambers.Quay
