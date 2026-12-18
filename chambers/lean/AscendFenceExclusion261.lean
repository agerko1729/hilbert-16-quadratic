import AscendFenceTrap261
import AscendFenceLip261
import AscendFenceSwing261

/-! An attracting outermost orbit excludes any strict
outward comparison graph with the same angular coefficients. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Fence Pure)
open Bautin.Sky.Flight (past)
variable {p : Params} {m : Plane} {G : Orbit} {x y : ℝ} {z : ℝ → Space}

theorem fence_half (u : Fence p) : u.inside⊆aboveHalf := fun _ h => ⟨h.1,h.2.1⟩

theorem Well.fence_within (h : Well p m) (u : Fence p) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) : G⊆u.sector := by
  obtain ⟨r,hr,hl⟩ : ∃ r, 0<r ∧ launch m (-r)∈G := by
    obtain ⟨v,hv,hn,⟨T,hT,hP⟩,rfl⟩ := hp
    let L : Loop p.field := ⟨v,hv,hn,T,hT,hP⟩
    simpa only [neg_one_mul] using NestAnnulus.ray_hit L hs (-1) (by norm_num)
  have h₁ := (h.lip_at u _).mpr ((neg_neg_of_pos hr).trans (h.lip_pos u))
  obtain ⟨z,T,hz,hz'⟩ := Lift.of_periodic (f:=model p) (model_field p ▸ hp)
  have hv : Lift.up (launch m (-r))∈range z := hz'.symm ▸ mem_image_of_mem _ hl
  obtain ⟨t,ht⟩ := hv
  have hh : z t∈u.inside := by
    rw [ht]
    exact ⟨Wheel.up_pos _,by rwa [Lift.affine_up]⟩
  intro a ha
  obtain ⟨s,hs⟩ : Lift.up a∈range z := hz'.symm ▸ mem_image_of_mem _ ha
  have he (n : ℕ) : z (t+n*T)=z t := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,←add_assoc,hz.periodic,ih]
  obtain ⟨n,hn⟩ := exists_nat_gt ((s-t)/T)
  have ht : s≤t+n*T := by linarith only [(div_lt_iff₀ hz.pos).mp hn]
  have hw := (u.remains hz.toTrajectory ((he n).symm ▸ hh) ht).2
  rwa [hs,Lift.affine_up] at hw

theorem Well.fence_in_sector (h : Well p m) (u : Fence p) (hp : p.field.PeriodicOrbit G)
    (hs : Surrounds G m) (hm : launch m x∈G) : x<h.lip u :=
  (h.lip_at u _).mp (h.fence_within u hp hs hm)

theorem Well.fence_travel (h : Well p m) (u : Fence p) (hf : (Limit.fixed (model p)).Finite)
    (hy : y∈Ioo 0 (h.lip u)) : ∃ z, Trajectory (model p) z ∧
      affine (z 0)=launch m y ∧ past z⊆u.inside := by
  obtain ⟨z,hz₀,hz⟩ := Solution.complete (model p) (Lift.up_disk (launch m y))
  have h₀ : affine (z 0)=launch m y := by rw [hz₀,Lift.affine_up]
  have hs : z 0∈u.inside := ⟨by rw [hz₀];exact Wheel.up_pos _,by rw [h₀];exact (h.lip_at u y).mpr hy.2⟩
  have hv : compact (model p) (z 0)≠0 := by
    intro he
    have hh := congrArg Prod.snd (finite_zero hs.1.ne' he).2
    rw [h₀,←evalu,h.launch_rate] at hh
    exact (mul_pos hy.1 h.upper).ne' hh
  have ht := hz.trajectory hv
  exact ⟨z,ht,h₀,u.trapped hf ht hs⟩

theorem Well.fence_excludes (h : Well p m) (hf : (Limit.fixed (model p)).Finite)
    (hx : Cross p m x) (hg : ∀ y, x≤y → Cross p m y → deriv (Confinement.delta p.field m) y<0)
    (u : Fence p) : False := by
  have h₁ : x<h.lip u := h.fence_in_sector u hx.periodic hx.surrounds hx.launch_mem
  have hb (r : ℝ) (hr : r∈Ico x (h.lip u)) : HasRay p.field.reverse m r := by
    rcases hr.1.eq_or_lt with rfl|ht
    · exact (h.back_hit hx.ray.pos hx.ray.pos hx.hit).1
    obtain ⟨z,hz,he,hp⟩ := h.fence_travel u hf ⟨hx.ray.pos.trans ht,hr.2⟩
    have ha := h.half_exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos hz (hp.trans (fence_half u)) he ht
    obtain ⟨t,y,_,hy,_,hy'⟩ := h.half_predecessor hz (hp.trans (fence_half u)) ha (hx.ray.pos.trans ht) he
    exact (h.back_hit (hx.ray.pos.trans ht) hy hy').1
  obtain ⟨r,hr,he⟩ := exists_between h₁
  obtain ⟨z,hz,hz₀,hp⟩ := h.fence_travel u hf ⟨hx.ray.pos.trans hr,he⟩
  obtain ⟨y,v,hy,hv,heq,hm⟩ := half_past_max hz (hp.trans (fence_half u)) hz₀
  have hxy := hr.trans_le hy
  have hy₀ := hx.ray.pos.trans hxy
  have hy' : y<h.lip u := (h.lip_at u y).mp (heq ▸ (hp hv).2)
  have hh := h.greater_back hx hxy (fun t ht => hb t ⟨ht.1,ht.2.trans_lt hy'⟩)
    (fun t ht => hg t ht.1)
  obtain ⟨w,hw,hw₀,hw'⟩ := travel_past hz.solution hv
  have hv' : compact (model p) (w 0)≠0 := by
    rw [hw₀]
    intro he
    have ha := congrArg Prod.snd (finite_zero (hp hv).1.ne' he).2
    rw [heq,←evalu,h.launch_rate] at ha
    exact (mul_pos hy₀ h.upper).ne' ha
  have ht := hw.trajectory hv'
  have hplace : affine (w 0)=launch m y := by rw [hw₀,heq]
  have hwS := hw'.trans hp
  have ha := h.half_exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos ht (hwS.trans (fence_half u)) hplace hxy
  obtain ⟨t,s,hs,hs₀,ht',hhit⟩ := h.half_predecessor ht (hwS.trans (fence_half u)) ha hy₀ hplace
  have hsmall := hm s (w t) (hw' (subset_closure ⟨t,hs.le,rfl⟩)) ht'
  rw [(h.back_hit hy₀ hs₀ hhit).2] at hh
  exact hh.not_ge hsmall

theorem Well.no_fence (h : Well p m) (hp : Pure (model p)) (hd : Descends p m) :
    ¬Nonempty (Fence p) := by
  obtain ⟨x,hx,hg⟩ := hd
  rintro ⟨u⟩
  exact h.fence_excludes (h.region.finite_fixed hp) hx hg u

theorem Stack.no_front_fence (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β) :
    ¬Nonempty (Fence p) :=
  (s.larger_well hp hb).no_fence (s.larger_pure hp hb) (s.descends hp hb)

theorem Stack.no_back_fence (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β)
    (hn : p.field.cycles.encard=4) : ¬Nonempty (Fence p.flipped) := by
  obtain ⟨b,h⟩ := s.full_box hp hb
  have hh := s.full_short hp hb h
  obtain ⟨z,hm,hy⟩ := four_occupied hp.hp hn
  have he := ((FourCycles.disk_marks _).subset_good hm).1
  exact (h.lower_well hp hh he hy).no_fence (hp.pure_back (h.pure hp hh)) (h.back_descends hm hy)

end Chambers.Ascend
