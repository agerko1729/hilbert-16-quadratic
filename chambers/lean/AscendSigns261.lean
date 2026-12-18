import AscendHeight261

/-! Signs isolating an attracting exterior cycle, and the birth
of a full stack by a vertical shift above the trace graph. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable
open Confinement (horiz HasRay)
open Bautin (model)
variable {p : Params} {m : Plane} {r L x R : ℝ}

structure Span (p : Params) (m : Plane) (x R : ℝ) : Prop where
  lt : x<R
  ray : ∀ s∈Icc x R, HasRay p.field m s
  inner : 0<Confinement.delta p.field m x
  outer : Confinement.delta p.field m R<0

theorem Focused.signs (h : Focused p) (hf : 0≤Hopf.first (model p) (vertex p))
    (hc : Cross p m r) : ∃ x R, Span p m x R := by
  have ha : ∀ᶠ y in 𝓝 r, HasRay p.field m y :=
    (continuousAt_const.prodMk continuousAt_id).eventually (hc.ray.family hc.zero).2
  obtain ⟨u,v,hr,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  obtain ⟨x,hx,hl⟩ := exists_between hr.1
  obtain ⟨y,hy,hu⟩ := exists_between hr.2
  have hs (s : ℝ) (he : s∈Icc x y) := hv ⟨hx.trans_le he.1,he.2.trans_lt hu⟩
  have hg {L R : ℝ} (hL : x≤L) (hR : R≤y) (hr : L<R)
      (hneg : Confinement.delta p.field m L≤0) (hpos : 0≤Confinement.delta p.field m R) : False := by
    have hz (t : ℝ) (ht : t∈Icc L R) := hs t ⟨hL.trans ht.1,ht.2.trans hR⟩
    obtain ⟨s,hs,he,hd⟩ := find_cross true (f:=Confinement.delta p.field m) hr
      (fun s hs => ((hz s hs).regular hc.zero).1.sub analyticAt_id) ⟨hneg,hpos⟩
    exact (h.falls hf ⟨hc.zero,hc.pos,hz _ hs,sub_eq_zero.mp he⟩).not_ge hd
  have hz : Confinement.delta p.field m r=0 := sub_eq_zero.mpr hc.fix
  exact ⟨x,y,hl.trans hy,hs,lt_of_not_ge (fun hh => hg le_rfl hy.le hl hh hz.ge),
    lt_of_not_ge (fun hh => hg hl.le le_rfl hy hz.le hh)⟩

theorem fixed_ray {a : Base → Plane} {v : Base} (ha : AnalyticAt ℝ a v)
    (hr : HasRay (fit p v).field (a v) r) (he : (fit p v).field.eval (a v)=0) :
    ContinuousAt (fun u => Confinement.delta (fit p u).field (a u) r) v :=
  (regular_ray (fit_reg p).contDiffAt.analyticAt ha hr he).1.continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

theorem fixed_band {a : Base → Plane} {v : Base} (ha : AnalyticAt ℝ a v)
    (hr : ∀ r∈Icc L R, HasRay (fit p v).field (a v) r) (he : (fit p v).field.eval (a v)=0) :
    ∀ᶠ u in 𝓝 v, ∀ r∈Icc L R, HasRay (fit p u).field (a u) r := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro y hy
  have hv : ContinuousAt (fun z : Base × ℝ => (z.2,z.1)) (v,y) := by fun_prop
  exact hv.eventually (regular_ray (fit_reg p).contDiffAt.analyticAt ha (hr _ hy) he).2

theorem Span.keep {a : Base → Plane} {v : Base} (h : Span (fit p v) (a v) x R)
    (ha : AnalyticAt ℝ a v) (he : (fit p v).field.eval (a v)=0) :
    ∀ᶠ u in 𝓝 v, Span (fit p u) (a u) x R := by
  filter_upwards [fixed_band ha h.ray he,
    (fixed_ray ha (h.ray _ ⟨le_rfl,h.lt.le⟩) he).eventually_mem (Ioi_mem_nhds h.inner),
    (fixed_ray ha (h.ray _ ⟨h.lt.le,le_rfl⟩) he).eventually_mem (Iio_mem_nhds h.outer)]
    with u hu hl hr
  exact ⟨h.lt,hu,hl,hr⟩

theorem Span.under (s : Span p m x R) (he : p.field.eval m=0) (hy : 0<m.2) :
    ∀ r∈Ioc 0 R, HasRay p.field m r := by
  obtain ⟨u,hu,hu',_⟩ := find_cross false (f:=Confinement.delta p.field m) s.lt
    (fun r h => ((s.ray r h).regular he).1.sub analyticAt_id) ⟨s.inner.le,s.outer.le⟩
  have H : Cross p m u := ⟨he,hy,s.ray _ hu,sub_eq_zero.mp hu'⟩
  intro y hy
  rcases le_total y u with h|h
  · exact Confinement.disk_return H.periodic H.surrounds he (horiz p) H.ray.pos H.launch_mem y ⟨hy.1,h⟩
  exact s.ray _ ⟨hu.1.trans h,hy.2⟩

theorem Span.lift (s : Span p m x R) (hp : OneSide p)
    (he : p.field.eval m=0) (hy : 0<m.2) (ht : p.field.trace m=0) (hd : 0<p.field.det m)
    (hn : Hopf.first (model p) m<0) {V : Set (Coeff × Plane)} (hv : V∈𝓝 (model p,m)) :
    ∃ j a, (model (fit p (p.A,p.e,j)),a)∈V ∧ Nonempty (Stack (fit p (p.A,p.e,j)) a) := by
  have hd' : 0<det (model p) m := by rw [←field_det,model_field];exact hd
  have hz' : vel (model p) m=0 := (evalu _ _).symm.trans he
  obtain ⟨L,hL,hl⟩ := negative_test hz' ((trace _ _).symm.trans ht) hd' hn (s.ray x ⟨le_rfl,s.lt.le⟩).pos
  obtain ⟨a,ha,hs,he',_⟩ := branch (p:=p) (v:=base p) hp.hp.2.2.2 hy he hd
  have hmark : (fit p (base p)).field.eval (a (base p))=0 := by simpa [ha]
  have hspan : Span (fit p (base p)) (a (base p)) x R := by simpa [ha]
  have hr (r : ℝ) (hr : r∈Icc L R) : HasRay (fit p (base p)).field (a (base p)) r := by
    rw [original,ha];exact s.under he hy r ⟨hL.1.trans_le hr.1,hr.2⟩
  have hneg := fixed_ray hs (hr _ ⟨le_rfl,(hL.2.trans s.lt).le⟩) hmark
  have hcont := (fit_cont p).continuousAt.prodMk hs.continuousAt
  have hm : V∈𝓝 (model (fit p (base p)),a (base p)) := by simpa [ha]
  have test : ∀ᶠ u in 𝓝 (base p), 0<height p u → (model (fit p u),a u)∈V ∧
      Nonempty (Stack (fit p u) (a u)) := by
    filter_upwards [hspan.keep hs hmark,fixed_band hs hr hmark,
      hneg.eventually_mem (Iio_mem_nhds (show Confinement.delta (fit p (base p)).field (a (base p)) L<0 by simpa [ha])),
      he',hs.continuousAt.snd.eventually_mem (Ioi_mem_nhds (show 0<(a (base p)).2 by rwa [ha])),
      continuousAt_fst.eventually_mem (Ioi_mem_nhds (show 0<(base p).1 from hp.pos)),hcont.eventually_mem hm]
      with u hspan hh hl he hy hA hu ht
    exact ⟨hu,positive_pulse (one_fit hp hA) he hy ht ⟨hL.2,s.lt⟩ hh hl hspan.inner hspan.outer⟩
  have hc : ContinuousAt (fun j : ℝ => (p.A,p.e,j)) p.j := by fun_prop
  obtain ⟨j,hj,hh⟩ := (eventually_mem_nhdsWithin.and
    ((hc.eventually test).filter_mono (show 𝓝[>] p.j≤𝓝 p.j from nhdsWithin_le_nhds))).exists
  have hg := (vertex_eq hp he hy ht).2
  rw [Params.α,height_eq hp.hp,div_eq_zero_iff] at hg
  have hg := hg.resolve_right (add_pos zero_lt_one hp.pos).ne'
  refine ⟨j,_,hh ?_⟩
  change p.j<j at hj
  dsimp only [height,base] at hg ⊢
  linarith

end Chambers.Ascend
