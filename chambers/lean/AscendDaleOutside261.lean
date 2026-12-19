import AscendDaleRegion261
import AscendDaleFuture261

/-! Every periodic orbit enclosing the marked equilibrium is
inside the mixed sector. Its exterior travels outside the
convex disk, even at finite limiting points. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (future)
variable {p : Params} {m : Plane} {G : Orbit} {x y : ℝ} {z : ℝ → Space}

theorem Dale.within (h : Dale p m) (u : Flight p) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) : G⊆u.sector := by
  obtain ⟨r,hr,hl⟩ : ∃ r, 0<r ∧ launch m (-r)∈G := by
    obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
    let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
    simpa only [neg_one_mul] using NestAnnulus.ray_hit L hs (-1) (by norm_num)
  have h₁ := (h.sector_at u _).mpr ((neg_neg_of_pos hr).trans (h.edge_pos u))
  obtain ⟨z,T,hz,hz'⟩ := Lift.of_periodic (f:=model p) (model_field p ▸ hp)
  have hv : Lift.up (launch m (-r))∈range z := hz'.symm ▸ mem_image_of_mem _ hl
  obtain ⟨t,ht⟩ := hv
  have hh : z t∈u.inside := by
    rw [ht]
    exact ⟨Wheel.up_pos _,by rwa [Lift.affine_up]⟩
  intro a ha
  obtain ⟨s,hs⟩ : Lift.up a∈range z := hz'.symm ▸ mem_image_of_mem _ ha
  have hw := (u.remains hz.toTrajectory hh s).2
  rwa [hs,Lift.affine_up] at hw

theorem Dale.in_sector (h : Dale p m) (u : Flight p) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) (hm : launch m x∈G) : x<h.edge u :=
  (h.sector_at u _).mp (h.within u hp hs hm)

theorem Dale.exterior (h : Dale p m) {u : Flight p} (hp : p.field.PeriodicOrbit G)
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

theorem Dale.travel (h : Dale p m) (u : Flight p) (hf : (Limit.fixed (model p)).Finite)
    (hy : y∈Ioo 0 (h.edge u)) : ∃ z, Trajectory (model p) z ∧
      affine (z 0)=launch m y ∧ future z⊆u.inside := by
  obtain ⟨z,hz₀,hz⟩ := Solution.complete (model p) (Lift.up_disk (launch m y))
  have h₀ : affine (z 0)=launch m y := by rw [hz₀,Lift.affine_up]
  have hs : z 0∈u.inside := ⟨by rw [hz₀];exact Wheel.up_pos _,by rw [h₀];exact (h.sector_at u y).mpr hy.2⟩
  have hv : compact (model p) (z 0)≠0 := by
    intro he
    have hh := congrArg Prod.snd (finite_zero hs.1.ne' he).2
    rw [h₀,←evalu,h.launch_rate] at hh
    exact (mul_pos hy.1 h.upper).ne' hh
  have ht := hz.trajectory hv
  exact ⟨z,ht,h₀,u.trapped_future hf h.region ht hs⟩

end Chambers.Ascend
