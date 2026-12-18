import AscendDuetHorizon261

/-! Positive-side compactness with an arbitrary passive wall.
    The cut above the largest regular radius persists under
    perturbation, including at a weak mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement One.Stable
open Bautin (model)
open Bautin.Sky (Flight roofHalf Pure)
variable {p : Params} {m : Plane} {r R : ℝ}

structure Still (p : Params) (m : Plane) : Prop extends Well p m where
  pure : Pure (model p)
  safe : ¬Nonempty (Flight p)

theorem Horizon.still (h : Horizon p m) : Still p m :=
  ⟨h.well,h.box.choose_spec.pure h.toLargerSide h.short,h.safe⟩

theorem point (h : Well p m) {G : Orbit}
    (hp : p.field.PeriodicOrbit G) (hm : launch m r∈G) : Surrounds G m := by
  let w := h.region
  have hz : ∃ z, p.field.eval z=0 ∧ Surrounds G z := by
    obtain ⟨z,hz,hu,⟨T,hT,hp⟩,rfl⟩ := hp
    exact (show Loop p.field from ⟨z,hz,hu,T,hT,hp⟩).encloses
  obtain ⟨z,hz,hs⟩ := hz
  rcases lt_or_gt_of_ne (axis_zero w hz).1 with hx|hx
  swap
  · exact h.unique z hx hz ▸ hs
  let u := p.flipConjugacy w.pos.ne'
  have hpos : 0<(u.map z).2 := div_pos (neg_pos.mpr hx) w.pos
  have ht := upper_orbit (u.periodic hp) (Conjugacy.surrounds_map u.map hs) (u.equilibrium hz) hpos
  have hneg := ht (mem_image_of_mem _ hm)
  change 0< -(launch m r).2/p.A at hneg
  simp only [launch,Prod.snd_add,add_zero] at hneg
  exact (hneg.not_ge (div_neg_of_neg_of_pos (neg_neg_of_pos h.upper) w.pos).le).elim

theorem Still.limit (h : Still p m) {ι : Type*} {l : Ultrafilter ι}
    {q : ι → Params} {a : ι → Plane} {v : ι → ℝ}
    (hf : Tendsto (fun i => model (q i)) l (𝓝 (model p))) (hm : Tendsto a l (𝓝 m))
    (hr : ∀ᶠ i in (l:Filter ι), Cross (q i) (a i) (v i)) :
    ∃ r, Tendsto v l (𝓝 r) ∧ r∈Limits p m := by
  let w := h.region
  have he := h.zero
  have hu := h.pure
  have hs : SimpleZeros (model p) := fun x hx => (hu x hx).ne'
  have hG : ∀ᶠ i in (l:Filter ι), ∃ G, (field (model (q i))).PeriodicOrbit G ∧
      launch (a i) (v i)∈G ∧ Lift.up '' G⊆roofHalf :=
    hr.mono (fun i t => ⟨_,t.periodic,t.launch_mem,
      Bautin.Sky.upper_lift (upper_orbit t.periodic t.surrounds t.zero t.pos)⟩)
  have hh' := fun hg => h.safe ((w.upper hu).roof_flight hg)
  obtain ⟨x,hx,hk⟩ := Limit.periodic_within Bautin.Sky.closed_roof hf hs w.infinity hh' hG
  let r := x.1-m.1
  have ht : Tendsto v l (𝓝 r) := by simpa [launch,r] using hx.fst_nhds.sub hm.fst_nhds
  have hpos := ge_of_tendsto ht (hr.mono (fun i t => t.ray.pos.le))
  have hy' : x.2=m.2 := tendsto_nhds_unique (by simpa [launch] using hx.snd_nhds) hm.snd_nhds
  have ha : launch m r=x := by ext <;> simp [launch,r,hy']
  refine ⟨r,ht,?_⟩
  rcases hk with ⟨hk,htr⟩|⟨G,hG,hxG⟩
  · have hz := h.unique x (hy'.symm ▸ h.upper) ((evalu p x).trans hk)
    exact .inl ⟨by simp [r,hz],(trace p m).trans (hz ▸ htr)⟩
  rw [model_field] at hG
  have hz := point h.toWell hG (ha.symm ▸ hxG)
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
  exact .inr ⟨he,h.upper,disk_return hG hz he (horiz p) hp (ha.symm ▸ hxG) r ⟨hp,le_rfl⟩,
    periodic_fixed hG hz he (horiz p) hp (ha.symm ▸ hxG)⟩

theorem Still.compact (h : Still p m) : IsCompact (Limits p m) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hl
  have he : ∀ᶠr in (l:Filter ℝ), (r=0 ∧ p.field.trace m=0) ∨ Cross p m r := le_principal_iff.mp hl
  rcases Ultrafilter.eventually_or.mp he with hh|hh
  · exact ⟨0,.inl ⟨rfl,hh.exists.choose_spec.2⟩,
      (show Tendsto id l (𝓝 (0:ℝ)) from tendsto_const_nhds.congr' (hh.mono (fun _ hk => hk.1.symm)))⟩
  obtain ⟨x,hx,hm⟩ := h.limit (q:=fun _ => p) (a:=fun _ => m) (v:=id) tendsto_const_nhds tendsto_const_nhds hh
  exact ⟨x,hm,hx⟩

theorem Still.cut (h : Still p m) (hr : 0<R) (hv : Free p m R) :
    ∀ᶠ w in 𝓝 (base p,m),Free (fit p w.1) w.2 R := by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  change ¬∀ᶠ w in (l:Filter (Base × Plane)),∀x,Cross (fit p w.1) w.2 x → x<R at hn
  have hh := Ultrafilter.eventually_not.mpr hn
  push Not at hh
  obtain ⟨r,hx⟩ := hh.choice
  have hc := (tendsto_id.mono_left hl)
  obtain ⟨x,he,hm⟩ := h.limit ((fit_cont p).continuousAt.tendsto.comp hc.fst_nhds) hc.snd_nhds
    (hx.mono fun _ ht => ht.1)
  have hk := ge_of_tendsto he (hx.mono fun _ ht => ht.2)
  rcases hm with ⟨rfl,_⟩|hm
  · exact hr.not_ge hk
  exact (hv _ hm).not_ge hk

end Chambers.Ascend.Duets
