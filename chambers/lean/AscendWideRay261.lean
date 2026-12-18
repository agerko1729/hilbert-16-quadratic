import AscendWideLast261
import AscendTight261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {b : Positive.Profile} {m : Plane} {r : ℝ}

theorem wide_upper_point (h : FullBox p b) (w : LargerSide p) (hh : Short p)
    (he : p.field.eval m=0) (hy : p.A≤m.2) {G : Orbit}
    (hp : p.field.PeriodicOrbit G) (hm : launch m r∈G) : Surrounds G m := by
  have hz : ∃ z, p.field.eval z=0 ∧ Surrounds G z := by
    obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
    exact (show Loop p.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
  obtain ⟨z,hz,hs⟩ := hz
  rcases h.split_zero w hh he hy hz with hx|rfl
  swap
  · exact hs
  let u := p.flipConjugacy w.pos.ne'
  have hpos : 0<(u.map z).2 := div_pos (neg_pos.mpr hx) w.pos
  have ht := upper_orbit (u.periodic hp) (Conjugacy.surrounds_map u.map hs) (u.equilibrium hz) hpos
  have hneg := ht (mem_image_of_mem _ hm)
  change 0< -(launch m r).2/p.A at hneg
  simp only [launch,Prod.snd_add,add_zero] at hneg
  exact (hneg.not_ge (div_neg_of_neg_of_pos (neg_neg_of_pos (w.pos.trans_le hy)) w.pos).le).elim

theorem wide_limit_ray {ι : Type*} {l : Ultrafilter ι}
    {q : ι → Params} {a : ι → Plane} {v : ι → ℝ}
    (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p))) (hm : Tendsto a l (𝓝 m))
    (h : FullBox p b) (w : LargerSide p) (hh : Short p)
    (he : p.field.eval m=0) (hy : p.A≤m.2) (hn : ¬circuit (model p)) (hr : ∀ i, Cross (q i) (a i) (v i)) :
    ∃ r, Tendsto v l (𝓝 r) ∧ ((r=0 ∧ p.field.trace m=0) ∨ Cross p m r) := by
  have hu := h.pure w hh
  have hs : SimpleZeros (model p) := fun x hx => (hu x hx).ne'
  have hG : ∀ᶠ i in (l:Filter ι), ∃ G, (field (model (q i))).PeriodicOrbit G ∧
      launch (a i) (v i)∈G :=
    Eventually.of_forall (fun i => ⟨_,(hr i).periodic,(hr i).launch_mem⟩)
  obtain ⟨x,hx,hk⟩ := Limit.periodic_point hf hs w.infinity hn hG
  let r := x.1-m.1
  have ht : Tendsto v l (𝓝 r) := by simpa [launch,r] using hx.fst_nhds.sub hm.fst_nhds
  have hpos := ge_of_tendsto ht (Eventually.of_forall (fun i => (hr i).ray.pos.le))
  have hy' : x.2=m.2 := tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch m r=x := by ext <;> simp [launch,r,hy']
  refine ⟨r,ht,?_⟩
  rcases hk with ⟨hk,htr⟩|⟨G,hG,hxG⟩
  · have hz := h.unique_zero w hh.soft he hy ((evalu p x).trans hk) (hy'.symm ▸ hy)
    exact .inl ⟨by simp [r,hz],(trace p m).trans (hz ▸ htr)⟩
  rw [model_field] at hG
  have hz := wide_upper_point h w hh he hy hG (ha.symm ▸ hxG)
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
  exact .inr ⟨he,w.pos.trans_le hy,disk_return hG hz he (horiz p) hp (ha.symm ▸ hxG) r ⟨hp,le_rfl⟩,
    periodic_fixed hG hz he (horiz p) hp (ha.symm ▸ hxG)⟩

end Chambers.Ascend
