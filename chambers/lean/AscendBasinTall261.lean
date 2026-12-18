import AscendBasinWide261

/-! Continuation of a nest with a fixed negative
test before its outer return. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {x y L I J R : ℝ}

def tall (p : Params) (m : Plane) (J : ℝ) :=
  model p∈U ∧ Area p ∧ p.field.trace m<0 ∧ ∃ t : Stack p m,J<t.r

theorem tall.win (h : tall p m J) : Win p := ⟨h.1,h.2.1,m,h.2.2.1,⟨h.2.2.2.choose⟩⟩

theorem assemble (h : Index p) (ha : 0<p.A) (hb : 0≤p.β)
    (hz : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m<0) (hu : Area p → Clear p)
    (hi : I<J) (hj : J<R) (hh : ∀ r∈Icc I R,HasRay p.field m r)
    (hI : 0<δ p m I) (hJ : δ p m J<0) (hR : 0<δ p m R) : tall p m J := by
  obtain ⟨u,hu',hfix,_⟩ := find_cross false (f:=δ p m) hi
    (fun r h => ((hh r ⟨h.1,h.2.trans hj.le⟩).regular hz).1.sub analyticAt_id) ⟨hI.le,hJ.le⟩
  let H : Cross p m u := ⟨hz,hy,hh _ ⟨hu'.1,hu'.2.trans hj.le⟩,sub_eq_zero.mp hfix⟩
  obtain ⟨L,Q,hL,hl,hQ,hs,_,hv⟩ := sink_window H ht (hh _ ⟨le_rfl,(hi.trans hj).le⟩).pos hu'.1
  have hw : Waves p m L I J R := by
    refine ⟨hz,hy,ht,hl,hi,hj,?_,hs,hI,hJ,hR⟩
    intro r hr
    rcases le_total I r with hx|hx
    · exact hh _ ⟨hx,hr.2⟩
    exact hv _ ⟨hL.trans_le hr.1,hx.trans (hu'.1.trans hQ.le)⟩
  obtain ⟨s,_,_,hu',_⟩ := hw.roots
  have hd := area (h.sink ha hb s ht) s
  exact ⟨(hw.win h ha hb (hu hd)).1,hd,ht,s,hu'.1⟩

variable {V : Type*} {l : Filter V} {q : V → Params} {a : V → Plane} {b : V → ℝ}

theorem relay (ht : Tendsto (fun i => (model (q i),a i)) l (𝓝 (model p,m)))
    (he : p.field.eval m=0) (hr : HasRay p.field m x) (hb : Tendsto b l (𝓝 x)) :
    Tendsto (fun i => δ (q i) (a i) (b i)) l (𝓝 (δ p m x)) ∧
      ∀ᶠ i in l,HasRay (q i).field (a i) (b i) := by
  have hz := (ht.prodMk_nhds hb).prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ)))
  rw [←model_field] at he hr
  obtain ⟨hu,hv⟩ := Shove.valid he hr
  constructor
  · simpa [Function.comp_def,Shove.gap,δ,model_field] using hu.continuousAt.tendsto.comp hz
  simpa [model_field] using hz.eventually hv

theorem hold_band (ht : Tendsto (fun i => (model (q i),a i)) l (𝓝 (model p,m)))
    (he : p.field.eval m=0) (hr : ∀ r∈Icc L R,HasRay p.field m r) :
    ∀ᶠ i in l,∀ r∈Icc L R,HasRay (q i).field (a i) r := by
  rw [←model_field] at he hr
  have hz := ht.prodMk_nhds (tendsto_const_nhds (x:=(0:ℝ)))
  simpa [model_field] using hz.eventually (Shove.band he hr)

theorem outer_test {ι : Type*} {l : Ultrafilter ι} {q : ι → Params} {a : ι → Plane}
    (hn : Tendsto (fun i => (model (q i),a i)) l (𝓝 (model p,m)))
    (t : ∀ i,Stack (q i) (a i)) (ht : ∀ i,(q i).field.trace (a i)<0)
    (hu : ∀ i,model (q i)∈U) (hr : Tendsto (fun i => (t i).r) l (𝓝 x))
    (he : p.field.eval m=0) (hL : L<x) (hR : x<R)
    (hh : ∀ r∈Icc L R,HasRay p.field m r) (hD : δ p m R≠0) : 0<δ p m R := by
  have hg := (relay hn he (hh R ⟨(hL.trans hR).le,le_rfl⟩) tendsto_const_nhds).1
  apply lt_of_le_of_ne _ hD.symm
  apply ge_of_tendsto hg
  filter_upwards [hold_band hn he hh,hr.eventually (Ioo_mem_nhds hL hR)] with n hh hr
  exact (outside (t n) (hu n) (ht n) hr.2 (fun r h => hh r ⟨hr.1.le.trans h.1,h.2⟩)).le

end Chambers.Ascend.Basin