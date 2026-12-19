import QuaySolo261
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
theorem noncenter (k:Peak v a) (h:(decode v).α=0):∀ᶠ t in 𝓝[>] (0:ℝ),D a (t,v)≠0:=by
  obtain ⟨he,hw⟩:=Peak.focus k h
  have hn:∃ (n:ℕ) (s:ℝ),Focus.Test (decode v) n s ∧ s≠0:=by
    by_cases hz:Sct.Jump.Fade.score (decode v)=0
    swap;exact ⟨_,_,hw.cubic (sub_ne_zero.mp hz),hz⟩
    have hh:=sub_eq_zero.mp hz
    by_cases ha:(decode v).p=(decode v).pStar
    swap;exact ⟨_,_,hw.quintic hh ha,sub_ne_zero.mpr (Ne.symm ha)⟩
    have hk:=(decode v).k_gt k.index.high
    exact ⟨_,_,hw.septic hh ha hk.ne',by linarith only [hk]⟩
  obtain ⟨n,s,hn,hs⟩:=hn
  obtain ⟨g,b,hb,hc,hg,_,ht⟩:=(hn.order_sign hw).2
  filter_upwards [eventually_mem_nhdsWithin,ht,(hc.eventually_ne (hg.trans_ne (mul_ne_zero hb.ne' hs))).filter_mono nhdsWithin_le_nhds]
    with t ht hv hh
  change rayReturn (decode v).field (a v) t-t≠0
  rw [he,hv];exact mul_ne_zero (pow_ne_zero _ (show 0<t from ht).ne') hh

def Follows (a:Site→Plane) (v:Site) (x:ℝ):=∃ᶠ w:Node in 𝓝 (x,v),Solo a w.2 w.1
def LimitRay (a:Site→Plane) (v:Site) (x:ℝ):=(x=0 ∧ (decode v).α=0) ∨ Hit a v x
theorem LimitRay.sign (h:LimitRay a v x):0≤x:=h.elim (fun h=>h.1.ge) (fun h=>h.ray.pos.le)
theorem LimitRay.above (h:LimitRay a v x) (k:Peak v a):∃ t,x<t ∧ D a (t,v)≠0 ∧ Shelf a v t:=by
  rcases h with ⟨rfl,hh⟩|h
  · obtain ⟨r,hr,hi⟩:=Peak.tiny k hh
    obtain ⟨t,ht,hv⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 r from Ioo_mem_nhdsGT hr).and (noncenter k hh)).exists
    exact ⟨t,ht.1,hv,fun s hs=>hi.self_of_nhds _ ⟨hs.1,hs.2.trans ht.2.le⟩⟩
  have hs:Shelf a v x:=disk_return h.periodic h.surrounds h.zero (horiz _) h.ray.pos h.launch_mem
  have hn:∃ l∈Ioc 0 x,D a (l,v)≠0:=by
    rcases k.trace.eq_or_lt with hh|hh
    · obtain ⟨l,hl,hv⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 x from Ioo_mem_nhdsGT h.ray.pos).and (noncenter k (k.trace_eq.mp hh))).exists
      exact ⟨l,⟨hl.1,hl.2.le⟩,hv⟩
    obtain ⟨l,hl,hv⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 x from Ioo_mem_nhdsGT h.ray.pos).and
      ((sink_sign ⟨k.good h,hh⟩).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨l,⟨hl.1,hl.2.le⟩,(hv (hs _ ⟨hl.1,hl.2.le⟩)).ne⟩
  obtain ⟨l,hl,hv⟩:=hn
  obtain ⟨r,hr,he,ht⟩:=Ascend.Last.right_window h hl hv
  exact ⟨r,hr,he,fun t hh=>(le_total t l).elim (fun h'=>hs _ ⟨hh.1,h'.trans hl.2⟩) (fun h'=>ht _ ⟨h',hh.2⟩)⟩

theorem LimitRay.window (h:LimitRay a v x) (k:Peak v a) (hs:Shelf a v y):
    ∀ᶠ w:Node in 𝓝 (x,v),0<w.1 → Sct.Jump.window a w.2 w.1 y:=by
  have hh (l:ℝ) (hl:0<l):∀ᶠ w:Node in 𝓝 (x,v),Sct.Jump.window a w.2 l y:=
    (continuousAt_snd (p:=(x,v))).eventually (k.window (l:=l) (r:=y) (fun z hz=>hs _ ⟨hl.trans_le hz.1,hz.2⟩))
  rcases h with ⟨hx,ha⟩|h
  · obtain ⟨r,hr,hi⟩:=Peak.tiny k ha
    filter_upwards [hh r hr,continuousAt_snd.eventually hi] with w hw ht hpos s hs
    exact (le_total s r).elim (fun h=>ht _ ⟨hpos.trans_le hs.1,h⟩) (fun h=>hw _ ⟨h,hs.2⟩)
  obtain ⟨l,hl,hl'⟩:=exists_between h.ray.pos
  filter_upwards [hh l hl,continuousAt_fst.eventually_const_lt hl'] with w hw ht _ s hs
  exact hw _ ⟨ht.le.trans hs.1,hs.2⟩
theorem Follows.pos (hf:Follows a v x) (h:LimitRay a v x) (k:Peak v a) (hxy:x<y)
    (hs:Shelf a v y) (hn:D a (y,v)≠0):0<D a (y,v):=by
  refine lt_of_le_of_ne ?_ hn.symm
  by_contra! he
  have hu:=Peak.ca k (hs _ ⟨h.sign.trans_lt hxy,le_rfl⟩)
  have hl:∀ᶠ w:Node in 𝓝 (x,v),w.1<y ∧ D a (y,w.2)<0:=
    ((continuousAt_fst (p:=(x,v))).eventually_lt_const hxy).and ((continuousAt_snd (p:=(x,v))).eventually (hu.eventually_lt_const he))
  obtain ⟨w,ho,hh,hw⟩:=(hf.and_eventually (hl.and (h.window k hs))).exists
  exact hh.2.not_gt (ho.right hh.1 (hw ho.hit.ray.pos))
theorem Peak.adapt (k:Peak v a) (ht:Touch (decode v) (a v) x): LimitRay a v x:=
  ht.imp_left fun h=>⟨h.1,k.trace_eq.mp h.2⟩
def Drop (a:Site→Plane) (v:Site) (x:ℝ):=Down (decode v) (a v) x
variable {ι:Type*} {l:Ultrafilter ι} {b:ι→Site} {r:ι→ℝ}
theorem Peak.down_limit (k:Peak v a) (hb:Tendsto b l (𝓝 v)) (hs:∀ᶠ i in (l:Filter ι),Drop a (b i) (r i)):
    ∃x,Tendsto r l (𝓝 x) ∧ LimitRay a v x:=by
  obtain ⟨x,hx,ht⟩:=Quay.down_limit k.sound k.alt hb (k.smooth.continuousAt.tendsto.comp hb) hs
  exact ⟨_,hx,k.adapt ht⟩
theorem Peak.compact (k:Peak v a) (hc:¬circuit (F v)) (hb:Tendsto b l (𝓝 v)) (hs:∀ᶠ i in (l:Filter ι),Hit a (b i) (r i)):
    ∃x,Tendsto r l (𝓝 x) ∧ LimitRay a v x:=by
  obtain ⟨x,hx,ht⟩:=Quay.compact k.sound hc hb (k.smooth.continuousAt.tendsto.comp hb) hs
  exact ⟨_,hx,k.adapt ht⟩

end Chambers.Quay
