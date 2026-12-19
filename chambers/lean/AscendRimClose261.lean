import AscendRimTrap261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement One.Stable
open Bautin (model)
open Bautin.Sky (Rim)
open Bautin.Sky.Flight (future)
variable {p : Params} {m : Plane} {G : Orbit} {x y : ℝ} {z : ℝ → Space} {v : Space}

namespace Dale
variable (h : Dale p m)
include h
def rim_edge (_h : Dale p m) (u : Rim p) := u.path m.2-m.1
theorem rim_sector_at (u : Rim p) (x : ℝ) : launch m x∈u.sector ↔ x<h.rim_edge u := by
  change 0<(launch m x).2 ∧ 0<u.span (launch m x) ↔ _
  have he : (launch m x).2=m.2 := by simp [launch]
  rw [u.span_eq _ (he.symm ▸ h.upper),he,mul_pos_iff_of_pos_right h.upper]
  simp only [h.upper,true_and,rim_edge]
  change 0<u.path m.2-(m.1+x) ↔ _
  constructor <;> intro hh <;> linarith only [hh]

theorem rim_edge_pos (u : Rim p) : 0<h.rim_edge u := by
  apply (h.rim_sector_at u 0).mp
  have he : launch m 0=m := by simp [launch]
  rw [he]
  refine ⟨h.upper,?_⟩
  rw [u.span_run,←evalu,h.zero,Prod.snd_zero,sub_zero]
  exact u.run_pos h.upper

end Dale

theorem Dale.rim_within (h : Dale p m) (u : Rim p) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) : G⊆u.sector := by
  obtain ⟨r,hr,hl⟩ : ∃ r, 0<r ∧ launch m (-r)∈G := by
    obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
    let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
    simpa only [neg_one_mul] using NestAnnulus.ray_hit L hs (-1) (by norm_num)
  have h₁ := (h.rim_sector_at u _).mpr ((neg_neg_of_pos hr).trans (h.rim_edge_pos u))
  obtain ⟨z,T,hz,hz'⟩ := Lift.of_periodic (f:=model p) (model_field p ▸ hp)
  have hv : Lift.up (launch m (-r))∈range z := hz'.symm ▸ mem_image_of_mem _ hl
  obtain ⟨t,ht⟩ := hv
  have hh : z t∈u.inside := by
    rw [ht]
    exact ⟨Wheel.up_pos _,by rwa [Lift.affine_up]⟩
  intro a ha
  obtain ⟨s,hs⟩ : Lift.up a∈range z := hz'.symm ▸ mem_image_of_mem _ ha
  obtain ⟨b,hb,he⟩ := hz.periodic.exists_mem_Ico hz.pos s t
  have hw : affine (z s)∈u.sector := by
    simpa [←he] using (u.remains hz.toTrajectory hh hb.1).2
  rwa [hs,Lift.affine_up] at hw

theorem Dale.rim_in_sector (h : Dale p m) (u : Rim p) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) (hm : launch m x∈G) : x<h.rim_edge u :=
  (h.rim_sector_at u _).mp (h.rim_within u hp hs hm)

theorem Dale.rim_exterior (h : Dale p m) {u : Rim p} (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) (hm : launch m x∈G) (hx : 0<x)
    (hz : Trajectory (model p) z) (hw : future z⊆u.inside)
    (h₀ : affine (z 0)=launch m y) (hy : x<y) : ∀ v∈future z, affine v≠m := by
  obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
  let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
  let B := Perko.Chart.frame
  obtain ⟨r⟩ := NestAnnulus.radius L (horiz p) h.zero hs
  have he := NestAnnulus.unique_hit L (horiz p) h.zero hs r.pos hx r.hit hm
  have hout : affine (z 0)∉B.chords L := by
    rw [h₀,r.interval y (hx.trans hy).le,he]
    exact hy.not_ge
  have hin : m∈B.chords L \ range L.z := by
    refine ⟨?_,?_⟩
    · simpa only [show launch m 0=m by simp [launch]] using (r.interval 0 le_rfl).mpr r.pos.le
    rintro ⟨t,ht⟩
    exact L.regular t (ht.symm ▸ h.zero)
  have ho := B.open_disk (horiz p) L
  have hp₀ : z 0∈future z := subset_closure ⟨0,by simp,rfl⟩
  have hpos := hz.height_pos (hw hp₀).1
  intro w hw' he'
  have hW := (Wheel.chart_cont (hw hw').1).eventually_mem (ho.mem_nhds (he'.symm ▸ hin))
  obtain ⟨a,ha,t,ht,rfl⟩ := mem_closure_iff_nhds.mp hw' _ hW
  exact hout ((clock_chords hz hpos (horiz p) L t 0).mp ha.1)

theorem Dale.rim_travel (h : Dale p m) (u : Rim p) (hf : (Limit.fixed (model p)).Finite)
    (hy : y∈Ioo 0 (h.rim_edge u)) : ∃ z, Trajectory (model p) z ∧
      affine (z 0)=launch m y ∧ future z⊆u.inside := by
  obtain ⟨z,hz₀,hz⟩ := Solution.complete (model p) (Lift.up_disk (launch m y))
  have h₀ : affine (z 0)=launch m y := by rw [hz₀,Lift.affine_up]
  have hs : z 0∈u.inside := ⟨by rw [hz₀];exact Wheel.up_pos _,by rw [h₀];exact (h.rim_sector_at u y).mpr hy.2⟩
  have hv : compact (model p) (z 0)≠0 := by
    intro he
    have hh := congrArg Prod.snd (finite_zero hs.1.ne' he).2
    rw [h₀,←evalu,h.launch_rate] at hh
    exact (mul_pos hy.1 h.upper).ne' hh
  have ht := hz.trajectory hv
  exact ⟨z,ht,h₀,u.trapped_future hf h.region ht hs⟩

theorem Dale.rim_extrema (h : Dale p m) {u : Rim p} (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m) {s : ℝ} (hs : s≠0) :
    ∃ v∈Limit.omega z, 0<s*p.R (affine v).2 := by
  let S := Limit.omega z
  have hsol := hz.solution
  have hc : IsCompact S := disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ hv => Limit.in_disk hsol hv)
  have hS : S.Nonempty := by
    obtain ⟨w,_,hw⟩ := disk_compact.exists_mapClusterPt_of_frequently (l:=atTop)
      (Eventually.of_forall hsol.mem).frequently
    exact ⟨w,hw⟩
  have hcont : ContinuousOn (fun v => s*(affine v).2) S := fun v hv =>
    (continuousAt_const.mul (Wheel.chart_cont (hp (omega_future hv)).1).snd).continuousWithinAt
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hS hcont
  obtain ⟨a,ha,ha₀,ha'⟩ := Limit.travels hsol hv
  let b := a
  have hb : Solution (model p) b := ha
  have hb' : ∀ t, b t∈future z := fun t => omega_future (ha' _)
  have h₀ : b 0=v := by simpa [b] using ha₀
  have hW : ∀ t, 0<(b t).2 := fun t => (hp (hb' t)).1
  have hy := (hp (hb' 0)).2.1
  have hm : vel (model p) (affine (b 0))≠0 := by
    intro hm
    exact he _ (hb' 0) (h.unique _ hy ((evalu _ _).trans hm))
  have hh := hb.trajectory (s:=0) (fun e => hm (finite_zero (hW _).ne' e).2)
  refine ⟨v,hv,?_⟩
  rw [←h₀]
  exact extremal_force hh hW hm hy hs (fun t => by rw [h₀];exact hmin (ha' _))

theorem Dale.rim_swing (h : Dale p m) {u : Rim p} (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m) :
    ∃ a b, a<b ∧ 0<a ∧ (affine (z a)).2<m.2 ∧ m.2<(affine (z b)).2 := by
  obtain ⟨v,hv,h₁⟩ := h.rim_extrema hz hp he (s:=1) one_ne_zero
  obtain ⟨w,hw,h₂⟩ := h.rim_extrema hz hp he (s:= -1) (by norm_num)
  have hu := hp (omega_future hv)
  have ht := hp (omega_future hw)
  rw [one_mul,(h.sign_R hu.2.1).1] at h₁
  rw [neg_one_mul,neg_pos,(h.sign_R ht.2.1).2] at h₂
  obtain ⟨a,ha,hA⟩ := Limit.visit hv ((Wheel.chart_cont hu.1).snd.eventually_mem (Iio_mem_nhds h₁)) 0
  obtain ⟨b,hb,hB⟩ := Limit.visit hw ((Wheel.chart_cont ht.1).snd.eventually_mem (Ioi_mem_nhds h₂)) a
  exact ⟨a,b,hb,ha,hA,hB⟩


section
variable {u : Rim p}
theorem rim_future_pos (hz : Trajectory (model p) z) (hp : future z⊆u.inside) : ∀ t, 0<(z t).2 :=
  hz.height_pos (hp (subset_closure ⟨0,by simp,rfl⟩)).1

theorem Dale.rim_later (h : Dale p m) (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m) :
    ∃ t, 0<t ∧ m.1<(affine (z t)).1 ∧ (affine (z t)).2=m.2 := by
  have hw := rim_future_pos hz hp
  obtain ⟨a,b,hab,hb,ha,hh⟩ := h.rim_swing hz hp he
  let y := fun t => m.2-(affine (z t)).2
  have hy (t : ℝ) : HasDerivAt y (-((z t).2*(vel (model p) (affine (z t))).2)) t := by
    have hv : HasDerivAt (fun t => (affine (z t)).2) ((z t).2*(vel (model p) (affine (z t))).2) t :=
      (hz.affine_rate (hw t).ne').snd
    exact hv.const_sub m.2
  by_contra! hn
  have hc := Excursion.upcross hab (fun t _ => (hy t).differentiableAt) (by
    intro t ht ht'
    have hneg := hb.trans_le ht.1
    have heq := (sub_eq_zero.mp ht').symm
    have hx : (affine (z t)).1<m.1 := by
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hh => hn t hneg hh heq)
      intro h₁
      exact he _ (subset_closure ⟨t,hneg.le,rfl⟩) (Prod.ext h₁ heq)
    rw [(hy t).deriv,←evalu,←launch_at heq,h.launch_rate]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (hw t) (mul_neg_of_neg_of_pos (sub_neg.mpr hx) h.upper)))
    (sub_nonneg.mpr ha.le)
  exact (sub_neg.mpr hh).not_ge hc.le

theorem Dale.rim_successor (h : Dale p m) (hz : Trajectory (model p) z)
    (hp : future z⊆u.inside) (he : ∀ v∈future z, affine v≠m)
    (hx : 0<x) (h₀ : affine (z 0)=launch m x) :
    ∃ t y, 0<t ∧ 0<y ∧ affine (z t)=launch m y ∧
      p.field.FirstHit (markRay m) (launch m x) (launch m y) := by
  have hw := rim_future_pos hz hp
  obtain ⟨a,ha,ha₁,ha₂⟩ := h.rim_later hz hp he
  obtain ⟨b,hb,hb'⟩ := h.after hz (hw _) hx h₀
  have hc : Continuous (affine ∘ z) := continuous_iff_continuousAt.mpr fun t =>
    (hz.affine_rate (hw t).ne').continuousAt
  let S := Icc b a ∩ {t | m.1≤(affine (z t)).1 ∧ (affine (z t)).2=m.2}
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_le continuous_const hc.fst).inter (isClosed_eq hc.snd continuous_const))
  have hi : a∈S := ⟨⟨le_of_not_gt (fun e => (hb' _ ⟨ha,e⟩).ne' ha₂),le_rfl⟩,ha₁.le,ha₂⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_isMinOn ⟨_,hi⟩ continuous_id.continuousOn
  have ht' := hb.trans_le ht.1.1
  have hpos := lt_of_le_of_ne ht.2.1 (fun e => he _ (subset_closure ⟨t,ht'.le,rfl⟩) (Prod.ext e.symm ht.2.2))
  have h₁ := (launch_at ht.2.2).symm
  have hh : ∀ s∈Ioo 0 t, affine (z s)∉markRay m := by
    rintro s hs ⟨r,hr,hv⟩
    have hy : (affine (z s)).2=m.2 := by rw [←hv];simp [launch]
    have hs' : b≤s := le_of_not_gt (fun e => (hb' _ ⟨hs.1,e⟩).ne' hy)
    have hc : m.1≤(affine (z s)).1 := by rw [←hv];exact le_add_of_nonneg_right hr.le
    exact hs.2.not_ge (hm ⟨⟨hs',hs.2.le.trans ht.1.2⟩,hc,hy⟩)
  have hr := clock_hit hz hw ht' hh
  rw [h₀,h₁,model_field] at hr
  exact ⟨t,_,ht',sub_pos.mpr hpos,h₁,hr⟩

theorem rim_future_max (hz : Trajectory (model p) z) (hp : future z⊆u.inside)
    (he : affine (z 0)=launch m x) :
    ∃ (r : ℝ) (v : Space), x≤r ∧ v∈future z ∧ affine v=launch m r ∧
      ∀ y a, a∈future z → affine a=launch m y → y≤r := by
  have hc : IsCompact (affine '' future z) := (Bautin.Sky.Flight.compact_future hz.solution).image_of_continuousOn
    (fun a ha => (Wheel.chart_cont (hp ha).1).continuousWithinAt)
  let T := affine '' future z ∩ {a : Plane | a.2=m.2}
  have h₀ : z 0∈future z := subset_closure ⟨0,by simp,rfl⟩
  have hx : launch m x∈T := ⟨⟨_,h₀,he⟩,by simp [launch]⟩
  have hh : IsCompact T := hc.inter_right (isClosed_eq continuous_snd continuous_const)
  obtain ⟨b,⟨⟨w,hw,hew⟩,hy⟩,hb⟩ := hh.exists_isMaxOn ⟨_,hx⟩ continuous_fst.continuousOn
  have h₁ : b=launch m (b.1-m.1) := Prod.ext (by simp [launch]) (by simpa [launch] using hy)
  have hu : ∀ s, launch m s∈T → s≤b.1-m.1 := by
    intro s hs
    have hv : m.1+s≤b.1 := hb hs
    linarith only [hv]
  exact ⟨_,w,hu x hx,hw,hew.trans h₁,fun y a h₁ h₂ => hu y ⟨⟨a,h₁,h₂⟩,by simp [launch]⟩⟩


end
theorem Dale.rim_restrains (h : Dale p m) (hf : (Limit.fixed (model p)).Finite)
    (hx : Cross p m x) (u : Rim p) : ∃ y,x<y ∧ Confinement.delta p.field m y≤0 ∧
    ∀ t∈Icc x y,HasRay p.field m t := by
  have h₁ : x<h.rim_edge u := h.rim_in_sector u hx.periodic hx.surrounds hx.launch_mem
  have hb (r : ℝ) (hr : r∈Ico x (h.rim_edge u)) : HasRay p.field m r := by
    rcases hr.1.eq_or_lt with rfl|ht
    · exact hx.ray
    obtain ⟨z,hz,he,hp⟩ := h.rim_travel u hf ⟨hx.ray.pos.trans ht,hr.2⟩
    have ha := h.rim_exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos hz hp he ht
    obtain ⟨t,y,_,hy,_,hy'⟩ := h.rim_successor hz hp ha (hx.ray.pos.trans ht) he
    exact (h.ahead (hx.ray.pos.trans ht) hy hy').1
  obtain ⟨r,hr,he⟩ := exists_between h₁
  obtain ⟨z,hz,hz₀,hp⟩ := h.rim_travel u hf ⟨hx.ray.pos.trans hr,he⟩
  obtain ⟨y,v,hy,hv,heq,hm⟩ := rim_future_max hz hp hz₀
  have hxy := hr.trans_le hy
  have hy₀ := hx.ray.pos.trans hxy
  have hy' : y<h.rim_edge u := (h.rim_sector_at u y).mp (heq ▸ (hp hv).2)
  obtain ⟨w,hw,hw₀,hw'⟩ := travel_future hz.solution hv
  have hv' : compact (model p) (w 0)≠0 := by
    rw [hw₀]
    intro he
    have ha := congrArg Prod.snd (finite_zero (hp hv).1.ne' he).2
    rw [heq,←evalu,h.launch_rate] at ha
    exact (mul_pos hy₀ h.upper).ne' ha
  have ht := hw.trajectory hv'
  have hplace : affine (w 0)=launch m y := by rw [hw₀,heq]
  have hwS := hw'.trans hp
  have ha := h.rim_exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos ht hwS hplace hxy
  obtain ⟨t,s,hs,hs₀,ht',hhit⟩ := h.rim_successor ht hwS ha hy₀ hplace
  have hsmall := hm s (w t) (hw' (subset_closure ⟨t,hs.le,rfl⟩)) ht'
  refine ⟨y,hxy,?_,fun t ht=> hb t ⟨ht.1,ht.2.trans_lt hy'⟩⟩
  rw [Confinement.delta,(h.ahead hy₀ hs₀ hhit).2];exact sub_nonpos.mpr hsmall

theorem Dale.rim_turns (h : Dale p m) (hf : (Limit.fixed (model p)).Finite)
    (hx : Cross p m x) (u : Rim p) (hl : ∀ᶠ y in 𝓝[>] x,0<Confinement.delta p.field m y) :
    ∃ y,x<y ∧ Cross p m y ∧ deriv (Confinement.delta p.field m) y≤0 := by
  obtain ⟨y,hy,hs,hh⟩ := h.rim_restrains hf hx u
  obtain ⟨w,hw,hW⟩ := (hl.and (Ioo_mem_nhdsGT hy)).exists
  have hb (s : ℝ) (hr : s∈Icc w y) := hh s ⟨hW.1.le.trans hr.1,hr.2⟩
  obtain ⟨r,hr,he,hd⟩ := find_cross false (f:=Confinement.delta p.field m) hW.2
    (fun t ht => ((hb t ht).regular h.zero).1.sub analyticAt_id) ⟨hw.le,hs⟩
  exact ⟨r,hW.1.trans_le hr.1,⟨h.zero,h.upper,hb r hr,sub_eq_zero.mp he⟩,hd⟩


end Chambers.Ascend
