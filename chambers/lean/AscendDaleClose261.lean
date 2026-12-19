import AscendDaleMax261
import AscendDaleAfter261
import AscendDaleOutside261
import AscendBasinWaves261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open One.Stable
open Bautin (model)
open Bautin.Sky (Flight)
open Bautin.Sky.Flight (future)
variable {p : Params} {m : Plane} {x : ℝ}

theorem Dale.ahead (h : Dale p m) {y : ℝ} (hy : 0<y) (hx : 0<x)
    (he : p.field.FirstHit (markRay m) (launch m y) (launch m x)) :
    HasRay p.field m y ∧ rayReturn p.field m y=x := by
  have hf := rayReturn_eq hx he
  refine ⟨⟨hy,hf.symm ▸ hx,by rw [h.launch_rate];exact (mul_pos hy h.upper).ne',
      by rw [hf,h.launch_rate];exact (mul_pos hx h.upper).ne',by rwa [hf]⟩,hf⟩

theorem Dale.restrains (h : Dale p m) (hf : (Limit.fixed (model p)).Finite)
    (hx : Cross p m x) (u : Flight p) : ∃ y,x<y ∧ Confinement.delta p.field m y≤0 ∧
    ∀ t∈Icc x y,HasRay p.field m t := by
  have h₁ : x<h.edge u := h.in_sector u hx.periodic hx.surrounds hx.launch_mem
  have hb (r : ℝ) (hr : r∈Ico x (h.edge u)) : HasRay p.field m r := by
    rcases hr.1.eq_or_lt with rfl|ht
    · exact hx.ray
    obtain ⟨z,hz,he,hp⟩ := h.travel u hf ⟨hx.ray.pos.trans ht,hr.2⟩
    have ha := h.exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos hz hp he ht
    obtain ⟨t,y,_,hy,_,hy'⟩ := h.successor hz hp ha (hx.ray.pos.trans ht) he
    exact (h.ahead (hx.ray.pos.trans ht) hy hy').1
  obtain ⟨r,hr,he⟩ := exists_between h₁
  obtain ⟨z,hz,hz₀,hp⟩ := h.travel u hf ⟨hx.ray.pos.trans hr,he⟩
  obtain ⟨y,v,hy,hv,heq,hm⟩ := future_max hz hp hz₀
  have hxy := hr.trans_le hy
  have hy₀ := hx.ray.pos.trans hxy
  have hy' : y<h.edge u := (h.sector_at u y).mp (heq ▸ (hp hv).2)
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
  have ha := h.exterior hx.periodic hx.surrounds hx.launch_mem hx.ray.pos ht hwS hplace hxy
  obtain ⟨t,s,hs,hs₀,ht',hhit⟩ := h.successor ht hwS ha hy₀ hplace
  have hsmall := hm s (w t) (hw' (subset_closure ⟨t,hs.le,rfl⟩)) ht'
  refine ⟨y,hxy,?_,fun t ht=> hb t ⟨ht.1,ht.2.trans_lt hy'⟩⟩
  rw [Confinement.delta,(h.ahead hy₀ hs₀ hhit).2];exact sub_nonpos.mpr hsmall

theorem Dale.turns (h : Dale p m) (hf : (Limit.fixed (model p)).Finite)
    (hx : Cross p m x) (u : Flight p) (hl : ∀ᶠ y in 𝓝[>] x,0<Confinement.delta p.field m y) :
    ∃ y,x<y ∧ Cross p m y ∧ deriv (Confinement.delta p.field m) y≤0 := by
  obtain ⟨y,hy,hs,hh⟩ := h.restrains hf hx u
  obtain ⟨w,hw,hW⟩ := (hl.and (Ioo_mem_nhdsGT hy)).exists
  have hb (s : ℝ) (hr : s∈Icc w y) := hh s ⟨hW.1.le.trans hr.1,hr.2⟩
  obtain ⟨r,hr,he,hd⟩ := find_cross false (f:=Confinement.delta p.field m) hW.2
    (fun t ht => ((hb t ht).regular h.zero).1.sub analyticAt_id) ⟨hw.le,hs⟩
  exact ⟨r,hW.1.trans_le hr.1,⟨h.zero,h.upper,hb r hr,sub_eq_zero.mp he⟩,hd⟩

end Chambers.Ascend
