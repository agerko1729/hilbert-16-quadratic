import AscendMixedBefore261
import AscendMixedOutside261
import AscendMixedInverse261
import AscendMixedPast261

/-! An attracting outermost cycle cannot coexist with the
infinite saddle circuit on its side. The first inverse return
would increase strictly everywhere past the last root, even
at the largest marked radius in the compact past. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (past)
variable {p : Params} {m : Plane} {x : ℝ}

theorem Well.excludes (h : Well p m) (hf : (Limit.fixed (model p)).Finite)
    (hx : Cross p m x) (hg : ∀ y, x≤y → Cross p m y → deriv (Confinement.delta p.field m) y<0)
    (u : Flight p) : False := by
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
  have ha := h.exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos ht hwS hplace hxy
  obtain ⟨t,s,hs,hs₀,ht',hhit⟩ := h.predecessor ht hwS ha hy₀ hplace
  have hsmall := hm s (w t) (hw' (subset_closure ⟨t,hs.le,rfl⟩)) ht'
  rw [(h.back_hit hy₀ hs₀ hhit).2] at hh
  exact hh.not_ge hsmall

end Chambers.Ascend
