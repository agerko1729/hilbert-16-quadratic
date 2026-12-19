import JettyRegular261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
variable {p:Params} {m:Plane} {L I J x y z t:ℝ}
namespace Curl
variable (w:Curl p m L I J)
include w
theorem outer_le (h:Cross p m x) (hx:J<x):0≤deriv (δ p m) x:=by
  by_contra! hn
  have hj:=w.core.1
  have hr (t:ℝ) (ht:t∈Icc J x):HasRay p.field m t:=
    disk_return h.periodic h.surrounds h.zero (horiz p) h.ray.pos h.launch_mem _ ⟨hj.trans_le ht.1,ht.2⟩
  obtain ⟨y,hy,h₀,hy'⟩:=find_cross true (f:=δ p m) hx
    (fun t ht=>((hr _ ht).regular w.zero).1.sub analyticAt_id) ⟨w.down.le,(sub_eq_zero.mpr h.fix).ge⟩
  obtain ⟨l,hl,hL,_⟩:=w.first
  obtain ⟨c,hc,hC,_⟩:=w.second
  exact w.no_four hL hC ⟨h.zero,h.pos,hr y hy,sub_eq_zero.mp h₀⟩ h (hl.2.trans hc.1) (hc.2.trans_le hy.1)
    (hy.2.lt_of_ne (fun he=>hn.not_ge (he ▸ hy')))
variable (hp:SinkMode p)
include hp
theorem exterior (h:Cross p m x) (hx:J<x):0<deriv (δ p m) x:=by
  refine lt_of_le_of_ne (w.outer_le h hx) ?_
  intro hn
  have hn:=hn.symm
  obtain ⟨a,ha,hs,he,_⟩ := branch (p:=p) (v:=base p) hp.range.2.2.2 h.pos h.zero
    (good_det (enclosed_good h.surrounds h.zero))
  let D := gapD p a
  let t := (x,base p)
  obtain ⟨hd,hr,hb,hq⟩ := action hp ha hs h w.sink hn
  obtain ⟨hf,hg⟩ := changes hd hr hb hq
  have h₀ : D t=0 := by simp only [D,t,gapD,original,ha];exact sub_eq_zero.mpr h.fix

  have hret:∀ᶠ z in 𝓝 t, HasRay (fit p z.2).field (a z.2) z.1:=
    (regular_ray (fit_reg p).contDiffAt.analyticAt hs (by simpa [ha] using h.ray) (by simpa [ha] using h.zero)).2
  have ht:∀ᶠ z in 𝓝 t,D z=D t → 0≤Motion.col D rad z:=by
    filter_upwards [continuousAt_snd.eventually (w.keeps ha hs he),hd.eventually_analyticAt,
      continuousAt_fst.eventually_mem (Ioi_mem_nhds hx), hret] with z hw hd hz hr he
    have hx' : Cross (fit p z.2) (a z.2) z.1 :=
      ⟨hw.zero,hw.pos,hr,sub_eq_zero.mp (he.trans h₀)⟩
    have hc:deriv (δ (fit p z.2) (a z.2)) z.1=Motion.col D rad z:=radial hd.differentiableAt
    rw [←hc]
    exact hw.outer_le hx' hz
  obtain ⟨z,⟨h₁,h₂⟩,he⟩:=(hf.and_eventually ht).exists
  exact h₂.not_ge (he h₁)


theorem nonflat (h:Cross p m x):deriv (δ p m) x≠0:=by
  rcases lt_trichotomy x J with hh|rfl|hh
  · exact w.inner_simple hp h hh
  · exact (w.down.ne (sub_eq_zero.mpr h.fix)).elim
  exact (w.exterior hp h hh).ne'
end Curl
end Chambers.Ascend.Basin