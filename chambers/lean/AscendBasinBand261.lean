import AscendBasinSigns261

/-! Signs isolating an repelling exterior cycle, and the birth
of a full stack by a vertical shift below the trace graph. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles One.Stable
open Confinement (horiz HasRay)
open Bautin (model)
variable {p : Params} {m : Plane} {r L x R : ℝ}

structure Band (p : Params) (m : Plane) (x R : ℝ) : Prop where
  lt : x<R
  ray : ∀ s∈Icc x R, HasRay p.field m s
  inner : Confinement.delta p.field m x<0
  outer : 0<Confinement.delta p.field m R

theorem Mark.signs (h : Mark p) (hf : Hopf.first (model p) (vertex p)=0)
    (hc : Cross p m r) : ∃ x R, Band p m x R := by
  have ha : ∀ᶠ y in 𝓝 r, HasRay p.field m y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hc.ray.family hc.zero).2
  obtain ⟨u,v,hr,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨x,hx,hl⟩ := exists_between hr.1
  obtain ⟨y,hy,hu⟩ := exists_between hr.2
  have hs (s : ℝ) (he : s∈Icc x y) := hv ⟨hx.trans_le he.1,he.2.trans_lt hu⟩
  have hg {L R : ℝ} (hL : x≤L) (hR : R≤y) (hr : L<R)
      (hneg : 0≤Confinement.delta p.field m L) (hpos : Confinement.delta p.field m R≤0) : False := by
    have hz (t : ℝ) (ht : t∈Icc L R) := hs t ⟨hL.trans ht.1,ht.2.trans hR⟩
    obtain ⟨s,hs,he,hd⟩ := find_cross false (f:=Confinement.delta p.field m) hr
      (fun s hs => ((hz s hs).regular hc.zero).1.sub analyticAt_id) ⟨hneg,hpos⟩
    exact (h.rises hf ⟨hc.zero,hc.pos,hz _ hs,sub_eq_zero.mp he⟩).not_ge hd
  have hz : Confinement.delta p.field m r=0 := sub_eq_zero.mpr hc.fix
  exact ⟨x,y,hl.trans hy,hs,lt_of_not_ge (fun hh => hg le_rfl hy.le hl hh hz.le),
    lt_of_not_ge (fun hh => hg hl.le le_rfl hy hz.ge hh)⟩

theorem Band.keep {a : Base → Plane} {v : Base} (h : Band (fit p v) (a v) x R)
    (ha : AnalyticAt ℝ a v) (he : (fit p v).field.eval (a v)=0) :
    ∀ᶠ u in 𝓝 v, Band (fit p u) (a u) x R := by
  filter_upwards [fixed_band ha h.ray he,
    (fixed_ray ha (h.ray _ ⟨le_rfl,h.lt.le⟩) he).eventually_mem (Iio_mem_nhds h.inner),
    (fixed_ray ha (h.ray _ ⟨h.lt.le,le_rfl⟩) he).eventually_mem (Ioi_mem_nhds h.outer)]
    with u hu hl hr
  exact ⟨h.lt,hu,hl,hr⟩

theorem Band.under (s : Band p m x R) (he : p.field.eval m=0) (hy : 0<m.2) :
    ∀ r∈Ioc 0 R, HasRay p.field m r := by
  obtain ⟨u,hu,hu',_⟩ := find_cross true (f:=Confinement.delta p.field m) s.lt
    (fun r h => ((s.ray r h).regular he).1.sub analyticAt_id) ⟨s.inner.le,s.outer.le⟩
  have H : Cross p m u := ⟨he,hy,s.ray _ hu,sub_eq_zero.mp hu'⟩
  intro y hy
  rcases le_total y u with h|h
  · exact Confinement.disk_return H.periodic H.surrounds he (horiz p) H.ray.pos H.launch_mem y ⟨hy.1,h⟩
  exact s.ray _ ⟨hu.1.trans h,hy.2⟩

theorem Band.lift (s : Band p m x R) (hp : Mark p) (hu : Clear p)
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m=0) (hd : 0<p.field.det m)
    (hn : 0<Hopf.first (model p) m) {V : Set (Coeff × Plane)} (hv : V∈𝓝 (model p,m)) :
    ∃ j a, (model (fit p (p.A,p.e,j)),a)∈V ∧ (fit p (p.A,p.e,j)).field.trace a<0 ∧
       model (fit p (p.A,p.e,j))∈U ∧ Area (fit p (p.A,p.e,j)) ∧ Nonempty (Stack (fit p (p.A,p.e,j)) a) := by
  have hd' : 0<det (model p) m := by rw [←field_det,model_field];exact hd
  have hz' : vel (model p) m=0 := (evalu _ _).symm.trans he
  obtain ⟨L,hL,hl⟩ := positive_test hz' ((trace _ _).symm.trans ht) hd' hn (s.ray x ⟨le_rfl,s.lt.le⟩).pos
  obtain ⟨a,ha,hs,he',_⟩ := branch (p:=p) (v:=base p) hp.range.2.2.2 hy he hd
  have hmark : (fit p (base p)).field.eval (a (base p))=0 := by simpa [ha]
  have hspan : Band (fit p (base p)) (a (base p)) x R := by simpa [ha]
  have hr (r : ℝ) (hr : r∈Icc L R) : HasRay (fit p (base p)).field (a (base p)) r := by
    rw [original,ha];exact s.under he hy r ⟨hL.1.trans_le hr.1,hr.2⟩
  have hneg := fixed_ray hs (hr _ ⟨le_rfl,(hL.2.trans s.lt).le⟩) hmark
  have hcont := (fit_cont p).continuousAt.prodMk hs.continuousAt
  have hm : V∈𝓝 (model (fit p (base p)),a (base p)) := by simpa [ha]
  have test : ∀ᶠ u in 𝓝 (base p), height p u<0 → (model (fit p u),a u)∈V ∧
      (fit p u).field.trace (a u)<0 ∧ model (fit p u)∈U ∧ Area (fit p u) ∧ Nonempty (Stack (fit p u) (a u)) := by
    filter_upwards [hu.zone hp.toArea.infinity,
      (beta_cont p (base p) hp.toArea.pos).eventually_mem (Ioi_mem_nhds (hp.theta.trans hp.toArea.back)),
      hspan.keep hs hmark,fixed_band hs hr hmark,
      hneg.eventually_mem (Ioi_mem_nhds (show 0<Confinement.delta (fit p (base p)).field (a (base p)) L by simpa [ha])),
      he',hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (show 0<(a (base p)).2 by rwa [ha])),
      continuousAt_fst.eventually_mem (Ioi_mem_nhds (show 0<(base p).1 from hp.toArea.pos)),hcont.eventually_mem hm]
      with u hc hb hspan hh hl he hy hA hu ht
    have hi := hp.toArea.toIndex.fit u
    obtain ⟨_,w⟩ := negative_pulse hi hA he hy ht ⟨hL.2,s.lt⟩ hh hl hspan.inner hspan.outer
    exact ⟨hu,w.sink,w.safe hi hA hb.le hc⟩
  have hc : ContinuousAt (fun j : ℝ => (p.A,p.e,j)) p.j := by fun_prop
  obtain ⟨j,hj,hh⟩ := (eventually_mem_nhdsWithin.and
    ((hc.eventually test).filter_mono (show 𝓝[<] p.j≤𝓝 p.j from nhdsWithin_le_nhds))).exists
  have hg := hp.pole
  rw [Params.α,height_eq hp.range,div_eq_zero_iff] at hg
  have hg := hg.resolve_right (add_pos zero_lt_one hp.toArea.pos).ne'
  refine ⟨j,_,hh ?_⟩
  change j<p.j at hj
  dsimp only [height,base] at hg ⊢
  linarith

end Chambers.Ascend.Basin
