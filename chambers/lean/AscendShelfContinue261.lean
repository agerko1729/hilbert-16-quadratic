import AscendShelfBan261

/-! Continue ordinary pairs from strict return signs
along a short translation. The first loss forces a
circuit excluding all preceding ordinary pairs. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open Bautin (model)
variable {x : U} {v : Site} {i b T : ℝ}

def Barrier (x : U) (i b : ℝ) (v : Site) :=
  ∀ k : Approach x v,Pulse v → circuit (model k.chart) →
    ∀ᶠ t in 𝓝[<] 0, ¬GoodPair x (glide i b v t) ∧
      ∀ j : Approach x (glide i b v t), ¬circuit (model j.chart)

def Stage (x : U) (i b : ℝ) (v : Site) :=
  LargerSide (form v) ∧ (Focused (form v) → Pulse v) ∧ Barrier x i b v

theorem origin_left (a : ℝ) : Tendsto (fun t => t-a) (𝓝[<] a) (𝓝[<] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,eventually_mem_nhdsWithin.mono (fun t h => show t-a<0 from sub_neg.mpr h)⟩
  have hc : Continuous (fun t : ℝ => t-a) := by fun_prop
  simpa only [sub_self] using (hc.tendsto a).mono_left
    (show 𝓝[<] a≤𝓝 a from nhdsWithin_le_nhds)

theorem Barrier.before {a : ℝ} (h : Barrier x i b (glide i b v a)) (k : Approach x (glide i b v a))
    (hs : Pulse (glide i b v a)) (hc : circuit (model k.chart)) :
    ∀ᶠ t in 𝓝[<] a, ¬GoodPair x (glide i b v t) ∧
      ∀ j : Approach x (glide i b v t), ¬circuit (model j.chart) := by
  filter_upwards [(origin_left a).eventually (h k hs hc)] with t hh
  rwa [action,show a+(t-a)=t by ring] at hh

theorem retain (hv : GoodPair x v) (_ht : 0<T)
    (hc : ∀ t∈Icc 0 T,ContinuousAt (glide i b v) t)
    (hs : ∀ t∈Ioc 0 T, Stage x i b (glide i b v t)) :
    ∀ t∈Icc 0 T, GoodPair x (glide i b v t) := by
  intro t h₀
  by_contra hn
  let f := glide i b v
  let S := {a∈Icc 0 T | ¬GoodPair x (f a)}
  have hl : closure S⊆Icc 0 T := closure_minimal (fun _ h => h.1) isClosed_Icc
  have hS := isCompact_Icc.of_isClosed_subset isClosed_closure hl
  have hh (a : ℝ) : (f a).2.2.2=0 := grounded (v:=v) hv.2.focus
  obtain ⟨a,ha,hm⟩ := hS.exists_isMinOn ⟨t,subset_closure ⟨h₀,hn⟩⟩ continuous_id.continuousOn
  have hg := hl ha
  have ha' : ¬GoodPair x (f a) := by
    intro hw
    obtain ⟨y,hy,_,hn⟩ := mem_closure_iff_nhds.mp ha _ ((hc a hg).eventually hw.persists)
    exact hn (hy (hh y))
  have hpos : 0<a := hg.1.lt_of_ne (by intro he;subst a;exact ha' (by simpa [f] using hv))
  have hd : ∀ᶠ y in 𝓝[<] a, GoodPair x (f y) := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with y hy
    by_contra hn
    exact hy.2.not_ge (hm (subset_closure ⟨⟨hy.1.le,hy.2.le.trans hg.2⟩,hn⟩))
  have htouch : Touch x (f a) := isClosed_closure.mem_of_tendsto
    ((hc _ hg).tendsto.mono_left nhdsWithin_le_nhds) (hd.mono fun _ h => h.1)
  obtain ⟨hw,hp,hr⟩ := hs _ ⟨hpos,hg.2⟩
  obtain ⟨k⟩ := htouch.approach hw (hh a)
  have hsign := hp k.focused
  by_cases hn : circuit (model k.chart)
  · obtain ⟨_,hy,hn,_⟩ := (hd.and (hr.before k hsign hn)).exists
    exact hn hy
  exact ha' ⟨htouch,k.twins hn hsign⟩

theorem cross_stage (hz : v.2.2.2=0) (ht : 0<T)
    (hs : ∀ t∈Ioc 0 T,Touch x (glide i b v t) ∧ Stage x i b (glide i b v t)) :
    ∃ t∈Ioc 0 T, GoodPair x (glide i b v t) := by
  by_contra! hn
  have hl (t : ℝ) (ht : t∈Ioc 0 T) :
      ∃ k : Approach x (glide i b v t),Pulse (glide i b v t) ∧ circuit (model k.chart) := by
    obtain ⟨hu,hw,hp,_⟩ := hs t ht
    obtain ⟨k⟩ := hu.approach hw hz
    have hv := hp k.focused
    exact ⟨k,hv,not_not.mp fun h => hn t ht ⟨hu,k.twins h hv⟩⟩
  obtain ⟨k,hp,hc⟩ := hl T ⟨ht,le_rfl⟩
  have hh := (hs T ⟨ht,le_rfl⟩).2.2.2.before k hp hc
  obtain ⟨t,ht,_,he⟩ := ((show ∀ᶠ t in 𝓝[<] T, t∈Ioo 0 T from Ioo_mem_nhdsLT ht).and hh).exists
  obtain ⟨k,_,hh⟩ := hl t ⟨ht.1,ht.2.le⟩
  exact he k hh

end Chambers.Ascend.Shelf