import SkiesMiddleRay261

/-! A lone source ray crossing persists to the right if no
two distinct crossings occur on the pencil. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Ray
open FourCycles (Field Orbit Surrounds launch markRay rayReturn ReturnAt)
open FourCycles.Confinement (HasRay)
open FourCycles.Perko.Chart
variable {p : Model} {m : Plane} {x : ℝ}

theorem Cross.extends (h : Cross p.field m x) (he : p.field.eval m=0) (hm : 0<m.2)
    (ht : 0<p.field.trace m) (hn : ∀ᶠ t in 𝓝 (0:ℝ), ¬Twice (p.tipped t).field m) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),(p.tipped t).HasOrbit m := by
  obtain ⟨a,_,ha,hs,hr⟩ := h.inside he hm ht
  have hr' (y : ℝ) (hy : y∈Icc a x) : HasRay (p.tipped 0).field m y := by rw [tipped_zero];exact hr _ hy
  have hx := hr' x ⟨ha.le,le_rfl⟩
  have hc : ContinuousAt (fun y:ℝ=>((0:ℝ),y)) x := continuousAt_const.prodMk continuousAt_id
  have hh := hc.eventually (tipped_regular_ray he hx).2
  obtain ⟨l,r,⟨hl,hr⟩,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨b,hb,hb'⟩ := exists_between hr
  have hreg (y : ℝ) (hy : y∈Icc a b) : HasRay (p.tipped 0).field m y := by
    rcases le_total y x with h'|h'
    · exact hr' _ ⟨hy.1,h'⟩
    exact hv ⟨hl.trans_le h',hy.2.trans_lt hb'⟩
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ),∀y∈Icc a b,HasRay (p.tipped t).field m y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    exact fun y hy=>(tipped_regular_ray he (hreg _ hy)).2
  let F := fun t y=>p.tippedGap m (t,y)
  have cont (y) (hy : y∈Icc a b) : ContinuousAt (fun t=>F t y) 0 :=
    (tipped_regular_ray he (hreg _ hy)).1.continuousAt.comp (f:=fun t => (t,y)) (continuousAt_id.prodMk continuousAt_const)
  have hi := hx.hit
  have heq : rayReturn (p.tipped 0).field m x=x := by rw [tipped_zero];exact h.2
  rw [heq] at hi
  have sg := Wheel.rising_sign (tipped_increases he hm hx.pos hi) (sub_eq_zero.mpr heq)
  have hp : 0<F 0 a := by simpa [F,tippedGap] using hs
  have hv := (cont a ⟨le_rfl,(ha.trans hb).le⟩).eventually_mem (Ioi_mem_nhds hp)
  have hw := cont b ⟨(ha.trans hb).le,le_rfl⟩
  have hz (t : ℝ) := (p.tipped_stationary t m).mpr he
  have hn' : F 0 b<0 := by
    by_contra! hk
    rcases hk.eq_or_lt with hk|hk
    · have hh : Cross (p.tipped 0).field m b := ⟨hreg _ ⟨(ha.trans hb).le,le_rfl⟩,sub_eq_zero.mp hk.symm⟩
      exact hn.self_of_nhds (hh.twice ⟨hx,heq⟩ (hz 0) hm hb.ne')
    obtain ⟨t,ht,hn,hr,ha',hb''⟩ := (sg.2.and
      ((hn.and (hnear.and (hv.and (hw.eventually_mem (Ioi_mem_nhds hk))))).filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨z,hz',hZ⟩ := between (hz t) (fun _ hy=>hr _ ⟨hy.1,hy.2.trans hb.le⟩) ha (mul_neg_of_pos_of_neg ha' ht)
    obtain ⟨y,hy,hY⟩ := between (hz t) (fun _ hy=>hr _ ⟨ha.le.trans hy.1,hy.2⟩) hb (mul_neg_of_neg_of_pos ht hb'')
    exact hn (hZ.twice hY (hz t) hm (hz'.2.trans hy.1).ne)
  filter_upwards [sg.1,hnear.filter_mono nhdsWithin_le_nhds,(hw.eventually_mem (Iio_mem_nhds hn')).filter_mono nhdsWithin_le_nhds] with t ht hr hh
  obtain ⟨y,_,hY⟩ := between (hz t) (fun _ hy=>hr _ ⟨ha.le.trans hy.1,hy.2⟩) hb (mul_neg_of_pos_of_neg ht hh)
  obtain ⟨G,_,hG,hR⟩ := hY.realize (hz t) hm
  exact ⟨G,hR.1,hG⟩
end Chambers.Skies.Median.Ray