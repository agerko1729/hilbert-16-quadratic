import AscendBasinSafe261
import AscendTight261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {b : Positive.Profile} {m : Plane} {r : ℝ}

theorem basin_upper_point (w : Area p) (hd : 0<p.field.det m)
    (he : p.field.eval m=0) (hy : 0<m.2) {G : Orbit}
    (hp : p.field.PeriodicOrbit G) (hm : launch m r∈G) : Surrounds G m := by
  have hz : ∃ z, p.field.eval z=0 ∧ Surrounds G z := by
    obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
    exact (show Loop p.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
  obtain ⟨z,hz,hs⟩ := hz
  rcases (axis_zero w hz).1.lt_or_gt with hx|hx
  swap
  · obtain ⟨z',hz',hu,⟨T,hT,hp⟩,rfl⟩ := hp
    let L : Loop p.field := ⟨z',hz',hu,T,hT,hp⟩
    have hg := enclosed_good (show Surrounds (range L.z) z from hs) hz
    exact (w.same hz he hx hy (good_det hg).le hd.le) ▸ hs
  let u := p.flipConjugacy w.pos.ne'
  have hpos : 0<(u.map z).2 := div_pos (neg_pos.mpr hx) w.pos
  have ht := upper_orbit (u.periodic hp) (Conjugacy.surrounds_map u.map hs) (u.equilibrium hz) hpos
  have hneg := ht (mem_image_of_mem _ hm)
  change 0< -(launch m r).2/p.A at hneg
  simp only [launch,Prod.snd_add,add_zero] at hneg
  exact (hneg.not_ge (div_neg_of_neg_of_pos (neg_neg_of_pos (hy)) w.pos).le).elim

theorem basin_limit_ray {ι : Type*} {l : Ultrafilter ι}
    {q : ι → Params} {a : ι → Plane} {v : ι → ℝ}
    (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p))) (hm : Tendsto a l (𝓝 m))
    (w : Area p) (hd : 0<p.field.det m)
    (he : p.field.eval m=0) (hy : 0<m.2) (hn : Clear p) (hr : ∀ i, Cross (q i) (a i) (v i)) :
    ∃ r, Tendsto v l (𝓝 r) ∧ ((r=0 ∧ p.field.trace m=0) ∨ Cross p m r) := by
  have hG : ∀ᶠ i in (l:Filter ι), ∃ G, (field (model (q i))).PeriodicOrbit G ∧
      launch (a i) (v i)∈G :=
    Eventually.of_forall (fun i => ⟨_,(hr i).periodic,(hr i).launch_mem⟩)
  obtain ⟨x,hx,hk⟩ := Limit.periodic_point hf hn.1 w.infinity hn.2 hG
  let r := x.1-m.1
  have ht : Tendsto v l (𝓝 r) := by simpa [launch,r] using hx.fst_nhds.sub hm.fst_nhds
  have hpos := ge_of_tendsto ht (Eventually.of_forall (fun i => (hr i).ray.pos.le))
  have hy' : x.2=m.2 := tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch m r=x := by ext <;> simp [launch,r,hy']
  refine ⟨r,ht,?_⟩
  rcases hk with ⟨hk,htr⟩|⟨G,hG,hxG⟩
  · have hz : x=m := Prod.ext (by rw [(axis_zero w ((evalu p x).trans hk)).2.1,(axis_zero w he).2.1,hy']) hy'
    exact .inl ⟨by simp [r,hz],(trace p m).trans (hz ▸ htr)⟩
  rw [model_field] at hG
  have hz := basin_upper_point w hd he hy hG (ha.symm ▸ hxG)
  have hp : 0<r := by
    rcases hpos.eq_or_lt with e|e
    swap
    · exact e
    rw [←e] at ha
    have ha' : x=m := by simpa [launch,show ((0,0):Plane)=0 from rfl] using ha.symm
    obtain ⟨z,hd,hu,⟨T,hT,hper⟩,rfl⟩ := hG
    obtain ⟨t,hv⟩ := hxG
    have hk := (show Loop p.field from ⟨z,hd,hu,T,hT,hper⟩).regular t
    exact (hk (by change p.field.eval (z t)=0; rw [hv,ha',he])).elim
  exact .inr ⟨he,hy,disk_return hG hz he (horiz p) hp (ha.symm ▸ hxG) r ⟨hp,le_rfl⟩,
    periodic_fixed hG hz he (horiz p) hp (ha.symm ▸ hxG)⟩

namespace Peak
variable {E : ℝ} (h : Peak p E)
def LimitRoot (r : ℝ) := (r=0 ∧ h.chart.field.trace h.src=0) ∨ Cross h.chart h.src r
theorem pick (hc : Clear h.chart) (v : ℕ → ℝ) (hv : ∀ n,Cross (fit p (h.v n)) (h.a n) (v n)) :
    ∃ r, Tendsto v tail (𝓝 r) ∧ h.LimitRoot r :=
  basin_limit_ray ((fit_cont p).continuousAt.tendsto.comp h.near) h.src_lim h.range h.positive h.zero h.upper hc hv

structure Radii where
  l : ℝ
  c : ℝ
  r : ℝ
  lc : l≤c
  cr : c≤r
  low : h.LimitRoot l
  mid : h.LimitRoot c
  high : h.LimitRoot r
  ll : Tendsto (fun n => (h.nests n).l) tail (𝓝 l)
  cc : Tendsto (fun n => (h.nests n).c) tail (𝓝 c)
  rr : Tendsto (fun n => (h.nests n).r) tail (𝓝 r)

theorem limits (hc : Clear h.chart) : Nonempty h.Radii := by
  obtain ⟨x,hx,hx'⟩ := h.pick hc _ (fun n => (h.nests n).low)
  obtain ⟨y,hy,hy'⟩ := h.pick hc _ (fun n => (h.nests n).mid)
  obtain ⟨z,hz,hz'⟩ := h.pick hc _ (fun n => (h.nests n).high)
  exact ⟨⟨x,y,z,le_of_tendsto_of_tendsto hx hy (Eventually.of_forall (fun n => (h.nests n).lc.le)),
    le_of_tendsto_of_tendsto hy hz (Eventually.of_forall (fun n => (h.nests n).cr.le)),
    hx',hy',hz',hx,hy,hz⟩⟩

end Peak
end Chambers.Ascend.Basin
