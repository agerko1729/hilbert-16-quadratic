import AscendMixedSafe261

/-! A mixed separatrix forces a positive exterior displacement
unless there is another larger crossing. This also applies
when the interior crossing is multiple. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (past)
variable {p : Params} {m : Plane} {x y : ℝ}

theorem Well.back_above (h : Well p m) (hx : Cross p m x) (hxy : x<y)
    (hr : ∀ t∈Icc x y, HasRay p.field.reverse m t) :
    x<rayReturn p.field.reverse m y := by
  let f := rayReturn p.field.reverse m
  have hz : f x=x := (h.back_hit hx.ray.pos hx.ray.pos hx.hit).2
  have ha := hr x ⟨le_rfl,hxy.le⟩
  obtain ⟨_,_,hh⟩ := ha.orbit h.back_zero hz
  have hu : 0<deriv (fun t => f t-x) x := by
    rw [((ha.regular h.back_zero).1.differentiableAt.hasDerivAt.sub_const x).deriv]
    exact hh.deriv_pos
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos hu (sub_eq_zero.mpr hz)
  obtain ⟨t,ht,ht'⟩ := ((show ∀ᶠ t in 𝓝[>] x, t∈Ioo x y from Ioo_mem_nhdsGT hxy).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  have hp := sub_pos.mp (sign_eq_one_iff.mp (ht'.trans (sign_pos (sub_pos.mpr ht.1))))
  have hc : ContinuousOn f (Icc t y) := fun z hz =>
    ((hr _ ⟨ht.1.le.trans hz.1,hz.2⟩).regular h.back_zero).1.continuousAt.continuousWithinAt
  by_contra! hn
  obtain ⟨r,hr',he⟩ := intermediate_value_Icc' ht.2.le hc ⟨hn,hp.le⟩
  have hh := (hr r ⟨ht.1.le.trans hr'.1,hr'.2⟩).reverse.2
  change rayReturn p.field.reverse.reverse m (f r)=r at hh
  rw [reverse_twice,he,hx.fix] at hh
  exact (ht.1.trans_le hr'.1).ne hh

def PastSign (p : Params) (m : Plane) (x : ℝ) := ∃ R, x<R ∧
    (∀ y∈Icc x R, HasRay p.field m y) ∧ 0<Confinement.delta p.field m R

theorem Well.outer (h : Well p m) (hf : (Limit.fixed (model p)).Finite)
    (hx : Cross p m x) (u : Flight p) : PastSign p m x ∨ ∃ y, x<y ∧ Cross p m y := by
  have h₁ : x<h.edge u := h.in_sector u hx.periodic hx.surrounds hx.launch_mem
  have hb (r : ℝ) (hr : r∈Ico x (h.edge u)) : HasRay p.field.reverse m r := by
    rcases hr.1.eq_or_lt with rfl|ht
    · exact (h.back_hit hx.ray.pos hx.ray.pos hx.hit).1
    obtain ⟨z,hz,he,hp⟩ := h.travel u hf ⟨hx.ray.pos.trans ht,hr.2⟩
    have ha := h.exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos hz hp he ht
    obtain ⟨t,y,_,hy,_,hy'⟩ := h.predecessor hz hp ha (hx.ray.pos.trans ht) he
    exact (h.back_hit (hx.ray.pos.trans ht) hy hy').1
  obtain ⟨r,hr,he⟩ := exists_between h₁
  obtain ⟨z,hz,hz₀,hp⟩ := h.travel u hf ⟨hx.ray.pos.trans hr,he⟩
  obtain ⟨y,v,hy,hv,heq,hm⟩ := past_max hz hp hz₀
  have hxy := hr.trans_le hy
  have hy₀ := hx.ray.pos.trans hxy
  have hy' : y<h.edge u := (h.sector_at u y).mp (heq ▸ (hp hv).2)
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
  have ha := h.exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos ht hwS hplace hxy
  obtain ⟨t,s,hs,hs₀,ht',hhit⟩ := h.predecessor ht hwS ha hy₀ hplace
  have hsmall := hm s (w t) (hw' (subset_closure ⟨t,hs.le,rfl⟩)) ht'
  let f := rayReturn p.field.reverse m
  have hh : f y=s := (h.back_hit hy₀ hs₀ hhit).2
  have h₀ : f x=x := (h.back_hit hx.ray.pos hx.ray.pos hx.hit).2
  have hret (t : ℝ) (ht : t∈Icc x y) := hb t ⟨ht.1,ht.2.trans_lt hy'⟩
  have hx' : x<s := hh ▸ h.back_above hx hxy hret
  rcases hsmall.eq_or_lt with e|he
  · exact .inr ⟨y,hxy,h.forward_fixed (hret _ ⟨hxy.le,le_rfl⟩) (hh.trans e)⟩
  left
  refine ⟨s,hx',?_,sub_pos.mpr ?_⟩
  · have hc : ContinuousOn f (Icc x y) :=
      fun z hz => ((hret _ hz).regular h.back_zero).1.continuousAt.continuousWithinAt
    intro r hr
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hxy.le hc (show r∈Icc (f x) (f y) by rwa [h₀,hh])
    have hd := (hret t ht).reverse.1
    change HasRay p.field.reverse.reverse m (f t) at hd
    rwa [he,reverse_twice] at hd
  rwa [rayReturn_eq hy₀ hhit]

theorem PastSign.below (hx : Cross p m x) (hy : Cross p m y) (hxy : x<y) (hs : PastSign p m y) :
    PastSign p m x := by
  obtain ⟨r,hr,hh,hg⟩ := hs
  refine ⟨r,hxy.trans hr,?_,hg⟩
  intro t ht
  rcases le_total t y with h|h
  · exact disk_return hy.periodic hy.surrounds hy.zero (horiz p) hy.ray.pos hy.launch_mem t ⟨hx.ray.pos.trans_le ht.1,h⟩
  exact hh t ⟨h,ht.2⟩

theorem Well.past_sign (h : Well p m) (hf : (Limit.fixed (model p)).Finite)
    (hb : 0≤p.β) (ht : p.field.trace m≠0) (hx : Cross p m x) (u : Flight p) : PastSign p m x := by
  rcases h.outer hf hx u with he|⟨y,hxy,hy⟩
  · exact he
  rcases h.outer hf hy u with he|⟨z,hyz,hz⟩
  · exact he.below hx hy hxy
  let s : Stack p m := ⟨x,y,z,hxy,hyz,hx,hy,hz,ht⟩
  exact (s.no_upper h.region hb ⟨u⟩).elim

end Chambers.Ascend
