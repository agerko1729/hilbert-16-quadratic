import SkiesJetAccount261

/-! A path component reaches a nonactive test at a bounded
parameter limit. We only need short straight paths near a
maximizer on the closure. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Patch
variable {p d D C:ℝ} {x y:Patch} {e:Bool}
def reached (e:Bool) (p C:ℝ) (x:Patch):Set Patch:={y|JoinedIn (region e p C) x y}
def eligible (e:Bool) (p C d D:ℝ) (x:Patch):Set Patch:={y|y∈reached e p C x ∧ Account e p d D y}
theorem extend {A:Set Patch} {y v:Patch} {t:ℝ} (hy:y∈A) (ht:0<t) (hf:∀s∈Ioc 0 t,line y v s∈A):
    JoinedIn A y (line y v t):=by
  have he:JoinedIn (Icc 0 t) (0:ℝ) t:=
    ((convex_Icc 0 t:Convex ℝ _).isPathConnected ⟨0,le_rfl,ht.le⟩).joinedIn 0 ⟨le_rfl,ht.le⟩ t ⟨ht.le,le_rfl⟩
  have hu:line y v '' Icc 0 t⊆A:=by
    rintro _ ⟨s,hs,rfl⟩
    rcases hs.1.eq_or_lt with rfl|hv
    · rwa [line_zero]
    exact hf s ⟨hv,hs.2⟩
  have hr:Continuous (line y v):=by unfold line;fun_prop
  simpa using (he.map hr.continuousOn).mono hu
theorem exceeds (hc:0<C) (hd:0<d) (hy:Terrain p y) (hr:y∈closure (eligible e p C d D x)) :
    ∃z∈eligible e p C d D x,score e p y<score e p z:=by
  let v:=dir e hy
  obtain ⟨U,hU,V,hV,h⟩:=mem_nhds_prod_iff.mp (hy.steps (e:=e) (D:=D) hc hd)
  obtain ⟨a,b,⟨ha,hb⟩,hw⟩:=mem_nhds_iff_exists_Ioo_subset.mp hV
  have hj:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 b:=Ioo_mem_nhdsGT hb
  have hh:Tendsto (line y v) (𝓝 0) (𝓝 y):=by simpa using (line_deriv y v).continuousAt.tendsto
  obtain ⟨t,ht,hu⟩:=(hj.and ((hh.eventually hy.near).filter_mono nhdsWithin_le_nhds)).exists
  have inc (z:Patch) (hz:z∈U) (r:ℝ) (hr:r∈Ioc 0 t):=
    h (a:=(z,r)) ⟨hz,hw ⟨ha.trans hr.1,hr.2.trans_lt ht.2⟩⟩ hr.1
  have hl:score e p y<score e p (line y v t):=(inc y (mem_of_mem_nhds hU) t ⟨ht.1,le_rfl⟩).1
  have he:ContinuousAt (fun z=>score e p (line z v t)) y:=
    (hu.toBase.score_smooth (e:=e)).continuousAt.comp (f:=fun z=>line z v t) (by unfold line;fun_prop)
  obtain ⟨w,hw,hw',hv⟩:=((mem_closure_iff_frequently.mp hr).and_eventually
    ((show ∀ᶠ z in 𝓝 y,z∈U from hU).and (he.eventually_const_lt hl))).exists
  have hp:=hw.1.target_mem
  have hk:=extend hp ht.1 (fun s hs=>(inc w hw' s hs).2.2 hp)
  exact ⟨_,⟨hw.1.trans hk,(inc w hw' t ⟨ht.1,le_rfl⟩).2.1 hw.2⟩,hv⟩

structure Border (e:Bool) (p:ℝ) (x:Patch):Prop extends Base p x where
  opens:0≤mark p x
  merit:L p x≤0
  live:0<key e p x
  out:¬Terrain p x
theorem exit (hc:0<C) (hx:x∈region e p C):∃y∈closure (reached e p C x),Border e p y:=by
  obtain ⟨d,D,hd,hg⟩:=hx.1.start (e:=e)
  let A:=eligible e p C d D x
  have hu:x∈A:=⟨JoinedIn.refl hx,hg⟩
  have ha:∀x∈A,Range p d (D+d) x:=fun _ h=>(h.2.data hd).1
  have hs:=bounded hd ha
  have ht:ContinuousOn (score e p) (closure A):=fun z hz=>(enclosure hd ha hz).score_smooth.continuousAt.continuousWithinAt
  obtain ⟨y,hy,hmax⟩:=hs.exists_isMaxOn ⟨x,subset_closure hu⟩ ht
  have hv:=enclosure hd ha hy
  have hj:0≤mark p y:=holds hy continuousAt_const hv.formulas.2.1.continuousAt (fun z hz=>sub_nonneg.mpr hz.2.opens.le)
  have hl:L p y≤0:=holds hy hv.formulas.1.continuousAt continuousAt_const (fun z hz=>hz.2.merit.le)
  have hk:d≤key e p y:=holds hy continuousAt_const hv.key_smooth.continuousAt (fun z hz=>(hz.2.data hd).2)
  refine ⟨y,closure_mono (fun _ hz=>hz.1) hy,hv,hj,hl,hd.trans_le hk,?_⟩
  intro hn
  obtain ⟨z,hz,hj⟩:=exceeds hc hd hn hy
  exact hj.not_ge (hmax (subset_closure hz))
end Chambers.Skies.Median.Jet.Patch