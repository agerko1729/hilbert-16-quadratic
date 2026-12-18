import RawTurn261
import NeutralUnique261

/-! A cycle surrounding a sink cannot disappear upon a small
    increase in the damping parameter. No simplicity is assumed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace FourCycles.Perko.Chart
variable {p : Chart} {m : Plane}

def HasOrbit (p : Chart) (m : Plane) := ∃ G, p.field.PeriodicOrbit G ∧ Surrounds G m

theorem sink_disk (he : p.field.eval m=0) (ht : p.field.trace m<0) (h : p.HasOrbit m) :
    ∃ a b, 0<a ∧ a<b ∧ rayReturn p.field m a<a ∧
      p.field.FirstHit (markRay m) (launch m b) (launch m b) ∧
      ∀ v ∈ Icc a b, Confinement.HasRay p.field m v := by
  obtain ⟨_,⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩,hs⟩ := h
  let L : Loop p.field := ⟨z,hz,hn,T,hT,hper⟩
  have hG : p.field.PeriodicOrbit (range z) := ⟨z,hz,hn,⟨T,hT,hper⟩,rfl⟩
  obtain ⟨r⟩ := NestAnnulus.radius L p.hor_T he hs
  have hi := Confinement.disk_return hG hs he p.hor_T r.pos r.hit
  have hgood := enclosed_good (L:=L) hs he
  have hneg := Confinement.sink_sign ⟨hgood,ht⟩
  obtain ⟨a,ha,hd⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 r.r from Ioo_mem_nhdsGT r.pos).and
    (hneg.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨a,r.r,ha.1,ha.2,sub_neg.mp (hd (hi _ ⟨ha.1,ha.2.le⟩)),selfHit he r.pos hG hs r.hit,
    fun _ hx => hi _ ⟨ha.1.trans_le hx.1,hx.2⟩⟩

theorem tipped_keeps_sink (he : p.field.eval m=0) (hm : 0<m.2) (ht : p.field.trace m<0)
    (h : p.HasOrbit m) : ∀ᶠ t in 𝓝[>] (0:ℝ), (p.tipped t).HasOrbit m := by
  obtain ⟨a,b,ha,hab,hneg,hh,hr⟩ := sink_disk he ht h
  have hb := ha.trans hab
  have hh' : (p.tipped 0).field.FirstHit (markRay m) (launch m b) (launch m b) := by rwa [tipped_zero]
  have hr' (y : ℝ) (hy : y ∈ Icc a b) : Confinement.HasRay (p.tipped 0).field m y := by
    rw [tipped_zero];exact hr y hy
  have hreg : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ Icc a b, Confinement.HasRay (p.tipped t).field m y := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    exact fun y hy => (tipped_regular_ray he (hr' y hy)).2
  have hd := tipped_increases he hm hb hh'
  have hz : p.tippedGap m (0,b)=0 := by simp [tippedGap,rayReturn_eq hb hh]
  have hpos := eventually_nhdsWithin_sign_eq_of_deriv_pos hd hz
  have hn : p.tippedGap m (0,a)<0 := by simpa [tippedGap] using sub_neg.mpr hneg
  have hca := (tipped_regular_ray he (hr' a ⟨le_rfl,hab.le⟩)).1.continuousAt
  have hca' : ContinuousAt (fun t => p.tippedGap m (t,a)) 0 :=
    hca.comp (f:=fun t => (t,a)) (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [self_mem_nhdsWithin,hreg.filter_mono nhdsWithin_le_nhds,
    hpos.filter_mono nhdsWithin_le_nhds,(hca'.eventually_mem (Iio_mem_nhds hn)).filter_mono nhdsWithin_le_nhds]
    with t ht hr hv hn
  change 0<t at ht
  change p.tippedGap m (t,a)<0 at hn
  rw [sub_zero,sign_pos ht,sign_eq_one_iff] at hv
  let D := fun y => p.tippedGap m (t,y)
  have hc : ContinuousOn D (Icc a b) := by
    intro y hy
    have hd := (tipped_regular_ray he (hr _ hy)).1.continuousAt
    exact (hd.comp (f:=fun v => (t,v)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc hab.le hc ⟨hn.le,hv.le⟩
  have hhit := (hr _ hy).hit
  rw [show rayReturn (p.tipped t).field m y=y from sub_eq_zero.mp hz] at hhit
  obtain ⟨L,_,hs,_⟩ := hit_loop ((p.tipped_stationary t m).mpr he) hm (ha.trans_le hy.1) hhit
  exact ⟨range L.z,⟨L.z,L.ode,L.moves,⟨L.T,L.pos,L.per⟩,rfl⟩,hs⟩

end FourCycles.Perko.Chart
