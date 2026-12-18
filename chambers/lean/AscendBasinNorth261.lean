import AscendBasinAbove261
import AscendBasinAlign261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {b : Positive.Profile} {m : Plane} {r : ℝ}

theorem basin_upper_ray {ι : Type*} {l : Ultrafilter ι}
    {q : ι → Params} {a : ι → Plane} {v : ι → ℝ}
    (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p))) (hm : Tendsto a l (𝓝 m))
    (w : Area p) (hd : 0<p.field.det m)
    (he : p.field.eval m=0) (hy : 0<m.2) (hn : ¬circuit (model p))
    (ha : ∀ᶠ i in (l:Filter ι),Limit.Above (model (q i))) (hr : ∀ i, Cross (q i) (a i) (v i)) :
    ∃ r, Tendsto v l (𝓝 r) ∧ ((r=0 ∧ p.field.trace m=0) ∨ Cross p m r) := by
  have hG : ∀ᶠ i in (l:Filter ι), ∃ G, (field (model (q i))).PeriodicOrbit G ∧
      launch (a i) (v i)∈G :=
    Eventually.of_forall (fun i => ⟨_,(hr i).periodic,(hr i).launch_mem⟩)
  obtain ⟨x,hx,hk⟩ := Limit.upper_point hf (fun _ => w.simple_up he hy hd)
    (w.fixed he hy hd) ha w.infinity hn hG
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
theorem above (n : ℕ) : Limit.Above (model (fit p (h.v n))) := by
  let t := h.nests n
  have ha := (h.members n).2.2.2.1
  have hh := h.range.toIndex.fit (h.v n)
  have hp := hh.sink ha.pos (ha.theta.trans ha.back).le t (h.sink n)
  intro z T hz u
  have hg := hz.projects
  rw [model_field] at hg
  have hv := upper_orbit hg (around t hp hg) t.low.zero t.low.pos (mem_range_self u)
  have ht : 0<(z u).1.2/(z u).2 := hv
  exact (by simpa using (lt_div_iff₀ (hz.interior u)).mp ht : 0<(z u).1.2).le

theorem up_pick (hc : ¬circuit (model h.chart)) (v : ℕ → ℝ) (hv : ∀ n,Cross (fit p (h.v n)) (h.a n) (v n)) :
    ∃ r, Tendsto v tail (𝓝 r) ∧ h.LimitRoot r :=
  basin_upper_ray ((fit_cont p).continuousAt.tendsto.comp h.near) h.src_lim h.range h.positive h.zero h.upper hc
    (Eventually.of_forall h.above) hv

theorem up_limits (hc : ¬circuit (model h.chart)) : Nonempty h.Radii := by
  obtain ⟨x,hx,hx'⟩ := h.up_pick hc _ (fun n => (h.nests n).low)
  obtain ⟨y,hy,hy'⟩ := h.up_pick hc _ (fun n => (h.nests n).mid)
  obtain ⟨z,hz,hz'⟩ := h.up_pick hc _ (fun n => (h.nests n).high)
  exact ⟨⟨x,y,z,le_of_tendsto_of_tendsto hx hy (Eventually.of_forall (fun n => (h.nests n).lc.le)),
    le_of_tendsto_of_tendsto hy hz (Eventually.of_forall (fun n => (h.nests n).cr.le)),
    hx',hy',hz',hx,hy,hz⟩⟩

theorem same_side (hq : 0<p.q) : ∃ b,∀ᶠ n in (tail:Filter ℕ),side (fit p (h.v n)) b := by
  have he (n : ℕ) := (regular_iff _).mp (h.members n).2.2.1.target_mem
  have ha (n : ℕ) : SimpleZeros (model (fit p (h.v n))) := fun z hz hh =>
    he n (.inl ⟨z,hz,.inl hh⟩)
  by_cases hv : ∀ᶠ n in (tail:Filter ℕ),side (fit p (h.v n)) false
  · exact ⟨false,hv⟩
  refine ⟨true,?_⟩
  filter_upwards [Ultrafilter.eventually_not.mpr hv] with n hn
  obtain ⟨b,hb⟩ := (h.members n).2.2.2.1.choose_side hq (ha n)
  cases b
  · exact (hn hb).elim
  exact hb

end Peak
end Chambers.Ascend.Basin
