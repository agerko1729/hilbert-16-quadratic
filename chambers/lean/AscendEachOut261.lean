import AscendDuets261

/-! A solitary repeller would have strictly outward
    displacement at a free exterior radius. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement Restoration One.Stable
open Bautin (model)
open Fence.Port (Pair)
variable {p : Params} {m : Plane} {x R : ℝ}

def Outward (p : Params) (m : Plane) :=
  ∃R,0<R ∧ Stem p m R ∧ Free p m R ∧ 0<D p m R

def Exits (p : Params) (m : Plane) := Outward p m ∧ ∃t,Cross p m t

theorem Outward.above (h : Outward p m) (s : Cross p m x) (hk : Free p m R) (hh : Span p m x R) :
    0<D p m R := by
  obtain ⟨T,hT,hs,hu,hd⟩ := h
  by_contra! hn
  rcases le_total R T with ht|ht
  · have hi : Span p m R T := hs.part (s.ray.pos.trans (hk _ s))
    obtain ⟨y,hy,h₀⟩ := intermediate_value_Icc ht (span_cont s.zero hi) ⟨hn,hd.le⟩
    exact (hk _ ⟨s.zero,s.pos,hi _ hy,sub_eq_zero.mp h₀⟩).not_ge hy.1
  have hi : Span p m T R := fun y hy=>hh y ⟨(hu _ s).le.trans hy.1,hy.2⟩
  obtain ⟨y,hy,h₀⟩ := intermediate_value_Icc' ht (span_cont s.zero hi) ⟨hn,hd.le⟩
  exact (hu _ ⟨s.zero,s.pos,hi _ hy,sub_eq_zero.mp h₀⟩).not_ge hy.1

theorem solo (h : Data (2,1) p m) (ht : p.field.trace m<0) : Exits p m := by
  obtain ⟨G,hG⟩ := h.mark
  obtain ⟨x,hs⟩ := crossed hG.2.1 h.high hG.1.1 hG.2.2
  have hg := enclosed_good hs.surrounds hs.zero
  have hN : (p.field.nest m).encard=1 := by rw [←model_field];exact congrArg Prod.snd h.size
  have hi : hits p.field m={x} := by
    symm
    apply (finite_singleton x).eq_of_subset_of_encard_le (singleton_subset_iff.mpr (show x∈hits p.field m from ⟨hs.ray,sub_eq_zero.mpr hs.fix⟩))
    rw [encard_singleton]
    exact (hit_count hg (horiz p) ht.ne).trans_eq hN
  obtain ⟨R,hR,hs'⟩ := longer hs
  have hf : Free p m R := by
    intro v hv
    have he : v∈hits p.field m := ⟨hv.ray,sub_eq_zero.mpr hv.fix⟩
    rw [hi,mem_singleton_iff] at he
    rwa [he]
  refine ⟨⟨R,hs.ray.pos.trans hR,hs',hf,?_⟩,x,hs⟩
  obtain ⟨L,hL,h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 x from Ioo_mem_nhdsGT hs.ray.pos).and
    ((sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hc : ∀r∈Icc L R,AnalyticAt ℝ (D p m) r := fun r hr => ((hs'.part hL.1 r hr).regular hs.zero).1.sub analyticAt_id
  have h₂ : D p m x=0 := sub_eq_zero.mpr hs.fix
  have hu {y : ℝ} (hy : y∈Icc L R) (he : D p m y=0) : y=x := by
    have hh : y∈hits p.field m := ⟨hs'.part hL.1 y hy,he⟩
    rwa [hi,mem_singleton_iff] at hh
  obtain ⟨y,hy,hzy,hdy⟩ := find_cross true hL.2 (fun y hy => hc y ⟨hy.1,hy.2.trans hR.le⟩)
    ⟨(h₁ (hs' _ ⟨hL.1,(hL.2.trans hR).le⟩)).le,h₂.ge⟩
  rw [hu ⟨hy.1,hy.2.trans hR.le⟩ hzy] at hdy
  by_contra! hn
  obtain ⟨z,hz,hzz,hdz⟩ := find_cross false hR (fun z hz => hc z ⟨hL.2.le.trans hz.1,hz.2⟩) ⟨h₂.ge,hn⟩
  rw [hu ⟨hL.2.le.trans hz.1,hz.2⟩ hzz] at hdz
  exact regular_cross h.live hs (le_antisymm hdz hdy)

theorem exits_of_span (he : p.field.eval m=0) (hy : 0<m.2) (hx : x∈Ioo 0 R)
    (hs : Span p m x R) (hk : Free p m R) (hp : D p m x<0) (hn : 0<D p m R) : Exits p m := by
  obtain ⟨r,hr,h₁⟩ := intermediate_value_Ioo hx.2.le (span_cont he hs) ⟨hp,hn⟩
  have ha : Cross p m r := ⟨he,hy,hs _ (Ioo_subset_Icc_self hr),sub_eq_zero.mp h₁⟩
  obtain ⟨T,ht,hT⟩ := longer ha
  refine ⟨⟨R,hx.1.trans hx.2,?_,hk,hn⟩,_,ha⟩
  intro y hy
  rcases le_total y x with hu|hu
  · exact hT _ ⟨hy.1,hu.trans (hr.1.trans ht).le⟩
  exact hs _ ⟨hu,hy.2⟩

theorem Outward.persists (h : Outward p m) (k : Still p m)
    (hh : ∀R>0,Stem p m R → ∃x∈Ioo 0 R,D p m x<0) :
    ∀ᶠw in 𝓝 (base p,m), (fit p w.1).field.eval w.2=0 → 0<w.2.2 → Exits (fit p w.1) w.2 := by
  obtain ⟨R,hR,hs,hk,hd⟩ := h
  obtain ⟨x,hx,hneg⟩ := hh R hR hs
  have hu := (hs.part hx.1).near k.zero
  filter_upwards [k.cut hR hk,hu.2,(hu.1 x ⟨le_rfl,hx.2.le⟩).eventually_mem (Iio_mem_nhds hneg),
    (hu.1 R ⟨hx.2.le,le_rfl⟩).eventually_mem (Ioi_mem_nhds hd)] with w hk hs hn hp he hy
  exact exits_of_span he hy hx hs hk hn hp

theorem Outward.cold (h : Outward p m) (k : Still p m) (ht : p.field.trace m<0)
    (hh : ∃t,Cross p m t) :
    ∀ᶠw in 𝓝 (base p,m), (fit p w.1).field.eval w.2=0 → 0<w.2.2 → Exits (fit p w.1) w.2 := by
  apply h.persists k
  intro R hR hs
  obtain ⟨_,v⟩ := hh
  have hg := enclosed_good v.surrounds v.zero
  obtain ⟨L,hL,h₁⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 R from Ioo_mem_nhdsGT hR).and
    ((sink_sign ⟨hg,ht⟩).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨L,hL,h₁ (hs _ (Ioo_subset_Ioc_self hL))⟩

end Chambers.Ascend.Duets.OneEach