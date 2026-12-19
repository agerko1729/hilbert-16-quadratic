import PorticoPennEnd261
open Set Filter
open scoped Topology
noncomputable section

namespace Chambers.Limit
variable {ι : Type*} {l : Ultrafilter ι} {F : ι → Coeff} {f : Coeff} {P : ι → Plane}

theorem periodic_mark (hf : Tendsto F l (𝓝 f)) (hs : SimpleZeros f)
    (hi : ¬badInfinity f) (hc : ¬circuit f)
    (hp : ∀ᶠ i in (l:Filter ι), ∃ G, (field (F i)).PeriodicOrbit G ∧ P i∈G) :
    ∃ m, Tendsto P l (𝓝 m) ∧ ((vel f m=0 ∧ 0<det f m ∧ tr f m=0) ∨
      ∃ G, (field f).PeriodicOrbit G ∧ m∈G) := by
  have he : ∀ᶠ i in (l:Filter ι), ∃ z T, ClosedOrbit (F i) z T ∧ z 0=Lift.up (P i) := by
    filter_upwards [hp] with i hh
    obtain ⟨G,hG,hP⟩ := hh
    obtain ⟨z,T,hz,hr⟩ := Lift.of_periodic hG
    have hv : Lift.up (P i) ∈ range z := by rw [hr]; exact mem_image_of_mem _ hP
    obtain ⟨t,ht⟩ := hv
    exact ⟨_,T,hz.shift t,by simpa using ht⟩
  obtain ⟨z,hz⟩ := he.choice
  obtain ⟨T,hT⟩ := hz.choice
  obtain ⟨D,hD⟩ := simple_period_bound hs hi hc
  have hc' := hT.mono (fun _ h => h.1)
  have hb : ∀ᶠ i in (l:Filter ι), T i∈Icc 0 D := by
    filter_upwards [hc',hf.eventually hD] with i h h' using ⟨h.pos.le,(h' _ _ h).le⟩
  obtain ⟨x,hx,hx'⟩ := Solution.extract (hc'.mono fun _ h => h.toTrajectory.solution) hf
  have hr (he : 0<(x 0).2) : Tendsto P l (𝓝 (affine (x 0))) := by
    refine ((Ridge.affine_cont he).tendsto.comp (hx' 0)).congr' ?_
    filter_upwards [hT] with i hi
    simp only [Function.comp_apply,hi.2,Lift.affine_up]
  by_cases he : weak f (x 0)
  · exact ⟨_,hr he.2.1,.inl ⟨(finite_zero he.2.1.ne' he.1.2).2,he.2.2⟩⟩
  have hm := not_stationary_local (fun h => simple_coordinates hs hi ⟨hx.mem 0,h⟩ he)
    hf hc' (hb.mono fun _ h => h.2) hx hx'
  obtain ⟨_,hP⟩ := closed_of_limit hf hc' hb hm hx'
  exact ⟨_,hr (hP.interior 0),.inr ⟨_,hP.projects,mem_range_self 0⟩⟩

end Chambers.Limit

namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
open Hinge.Pier (Yard)
open FourCycles (launch)
lemma hits_limit {ι:Type*} {l:Ultrafilter ι} {F:ι→Coeff} {r:ι→ℝ}
    (h:Yard f 0) (hc:¬circuit f) (hf:Tendsto F l (𝓝 f))
    (hh:∀ᶠt in (l:Filter ι),Hit (F t) (r t) ∧ vel (F t) 0=0):
    ∃x,Tendsto r l (𝓝 x) ∧ (x=0 ∨ Hit f x ∧ Shelf f x):=by
  have hp:∀ᶠt in (l:Filter ι),∃G,(field (F t)).PeriodicOrbit G ∧ launch 0 (r t)∈G:=by
    filter_upwards [hh] with t h
    obtain ⟨G,he,hG⟩:=h.1.1.orbit ((field_eval ..).trans h.2) (sub_eq_zero.mp h.1.2)
    exact ⟨G,hG.periodic,(he.symm.subset (mem_singleton _)).1⟩
  obtain ⟨p,ht,hs⟩:=Limit.periodic_mark hf h.1.simple h.1.inf hc hp
  have he:Tendsto r l (𝓝 p.1):=by simpa [launch] using ht.fst_nhds
  have hy:p.2=0:=(show 0=p.2 by simpa [launch] using ht.snd_nhds).symm
  have hpos:0≤p.1:=ge_of_tendsto he (hh.mono (fun _ h=>h.1.1.pos.le))
  refine ⟨_,he,?_⟩
  rcases hpos.eq_or_lt with hz|hx
  · exact .inl hz.symm
  rcases hs with hh|⟨G,hG,hp⟩
  · have eq:=h.1.unique hh.1 hh.2.1.le
    rw [eq] at hx;exact (lt_irrefl _ hx).elim
  have hr:=Hinge.on_rim hG (h.1.surround hG) h.2.1 h.2.2
  have hk:launch 0 p.1∈G:=by
    have hv:launch 0 p.1=p:=by ext <;>simp [launch,hy]
    rw [hv];exact hp
  exact .inr ⟨Hinge.fixed hr hG hx hk,hr.all hx ((Hinge.pegs _).mpr hk)⟩
lemma grove_compact (h:Yard f 0) (hc:¬circuit f) (hx:0<x):
    IsCompact {t:ℝ|x≤t ∧ Hit f t ∧ Shelf f t}:=by
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro l hl
  change ∀ᶠt in (l:Filter ℝ),x≤t ∧ Hit f t ∧ Shelf f t at hl
  obtain ⟨s,hs,hh⟩:=hits_limit (r:=id) h hc tendsto_const_nhds (hl.mono (fun _ he=>⟨he.2.1,h.1.zero⟩))
  have he:x≤s:=ge_of_tendsto hs (hl.mono (fun _ he=>he.1))
  exact ⟨s,⟨he,hh.resolve_left (hx.trans_le he).ne'⟩,tendsto_id'.mp hs⟩
lemma grove (h:Yard f 0) (hc:¬circuit f) (hz:tr f 0=0):Noncenter f:=by
  intro r hr
  by_contra! he
  obtain ⟨R,hR,hh⟩:=Hinge.Ore.short h.1.zero hz h.1.det
  obtain ⟨x,hx,hx'⟩:=exists_between (lt_min hr hR)
  have hs:Shelf f x:=fun _ ht=>hh.self_of_nhds h.1.zero _ ⟨ht.1,ht.2.trans_lt (hx'.trans_le (min_le_right ..))⟩
  have hi:Hit f x:=⟨hs x ⟨hx,le_rfl⟩,he _ ⟨hx,hx'.trans_le (min_le_left ..)⟩⟩
  obtain ⟨y,⟨hy,_,hs⟩,hm⟩:=(grove_compact h hc hx).exists_isGreatest ⟨x,le_rfl,hi,hs⟩
  have hy':=hx.trans_le hy
  have ht:∀ᶠt in 𝓝 y,FourCycles.Confinement.HasRay (field f) 0 t:=by
    have hl:ContinuousAt (fun t:ℝ=>((f,(0:Plane)),t)) y:=by fun_prop
    exact hl.eventually (Ascend.Basin.Vale.passes h.2.1.1 (hs _ ⟨hy',le_rfl⟩)).2
  obtain ⟨a,b,hh',ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp ht
  obtain ⟨z,hyz,hzb⟩:=exists_between hh'.2
  have hw:Shelf f z:=fun s hh=>(le_total s y).elim (fun h' =>hs _ ⟨hh.1,h'⟩) (fun h' =>ht ⟨hh'.1.trans_le h',hh.2.trans_lt hzb⟩)
  have ha:AnalyticOnNhd ℝ (gap f) (Ioc 0 z):=fun _ ht=>((hw _ ht).regular h.2.1.1).1.sub analyticAt_id
  have he':∃ᶠt in 𝓝[≠] x,gap f t=0:=Eventually.frequently ((show ∀ᶠt in 𝓝 x,t∈Ioo 0 r from
    Ioo_mem_nhds hx (hx'.trans_le (min_le_left ..))).filter_mono nhdsWithin_le_nhds |>.mono fun t ht=>he t ht)
  have hh:=ha.eqOn_of_preconnected_of_frequently_eq (g:=fun _=>0) (fun _ _=>analyticAt_const) isPreconnected_Ioc
    ⟨hx,hy.trans hyz.le⟩ he' (show z∈Ioc 0 z from ⟨hy'.trans hyz,le_rfl⟩)
  exact hyz.not_ge (hm ⟨hy.trans hyz.le,⟨hw _ ⟨hy'.trans hyz,le_rfl⟩,hh⟩,hw⟩)
end Chambers.Portico