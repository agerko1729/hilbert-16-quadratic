import SkiesSlide261
import RibbonCut261

/-! The affine factor L is positive over the disk. Its derivative
on the candidate line has fixed strict sign throughout the strip. -/
open Set Filter Function
noncomputable section
namespace Chambers.Skies.Drift.Good
open Chambers.Affine Wheel
variable {d : Drift} {p P : ℝ} (h : d.Good p) {x : Plane} {K : Set Plane}
include h

theorem coeff : d.q*d.s<d.W p := by
  have h₁ := sub_pos.mpr h.h₁
  have h₂ := sub_pos.mpr h.h₂
  unfold W
  linarith only [mul_pos (mul_pos (sub_pos.mpr h.hk) h₁) h₂,mul_pos h.hp h₁,mul_pos h.hp h₂]

theorem climbs (hx : x∈d.strip) (hl : d.L x=0) :
    0<(vel (d.f p) x).1+d.q*d.s*(vel (d.f p) x).2 := by
  have he : d.Q x=d.L x*d.Y x-(1+d.q*d.Y x)*(1+d.s*d.Y x) := by
    unfold Q L c Y;field_simp [h.hw.ne'];ring
  have hQ : d.Q x<0 := by rw [he,hl,zero_mul,zero_sub];exact neg_neg_of_pos (mul_pos hx.2.1 hx.2.2)
  rw [eval,hl]
  linarith only [mul_pos_of_neg_of_neg (sub_neg.mpr h.coeff) hQ]

theorem above (hc : Binest.Circle (d.f p) 0 K) (hh : K⊆d.strip) (hx : x∈K) : 0<d.L x := by
  obtain ⟨z,hz,_,⟨T,hT,ht⟩,rfl⟩ := hc.orbit
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := Collar.meet hc.around (v:=(-d.q*d.s,1)) (by simp)
  have hL : d.L (z s)=d.c := by simp [wedge] at hs;unfold L;linarith only [hs]
  obtain ⟨t,rfl⟩ := hx
  obtain ⟨u,hu,he⟩ := ht.exists_mem_Ioc hT t s
  rw [he]
  have hd (u : ℝ) : HasDerivAt (d.L ∘ z) ((vel (d.f p) (z u)).1+d.q*d.s*(vel (d.f p) (z u)).2) u := by
    have hv := hz u
    rw [field_eval] at hv
    have hx : HasDerivAt (fun t=>(z t).1) (vel (d.f p) (z u)).1 u := hv.fst
    have hy : HasDerivAt (fun t=>(z t).2) (vel (d.f p) (z u)).2 u := hv.snd
    exact (hx.add (hy.const_mul _)).add_const _
  exact Ribbon.rise (u:=d.L ∘ z) (continuous_iff_continuousAt.mpr fun u=>(hd u).continuousAt)
    (fun t he => (hd t).deriv.symm ▸ h.climbs (hh (mem_range_self t)) he) hu.1 (h.cp.trans_eq hL.symm).le

omit h in
theorem mix {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t∈Icc (0:ℝ) 1) : 0<(1-t)*a+t*b := by
  rcases ht.1.eq_or_lt with he|hp
  · simpa [←he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos hp hb)

theorem closed_disk (hc : Binest.Circle (d.f p) 0 K) (hs : K⊆d.strip) (hx : x∈closure (inner K)) :
    x∈d.strip ∧ 0≤d.L x := by
  have hk := periodic_guard (h.rotor hc.focus) h.positive hc.orbit hc.around
  obtain ⟨v,hv,t,ht,rfl⟩ := Binest.on_disk hk hx
  rw [zero_add,sub_zero]
  have ha := h.starts
  have hb := hs hv
  have hy : d.Y (t • v)=(1-t)*d.Y 0+t*d.Y v := by simp [Y];ring
  have hl : d.L (t • v)=(1-t)*d.c+t*d.L v := by simp [L];ring
  have he (q : ℝ) (hq : 0<1+q*d.Y 0) (hq' : 0<1+q*d.Y v) :
      0<1+q*d.Y (t • v) := by rw [hy];linarith only [mix hq hq' ht]
  exact ⟨⟨hy.symm ▸ mix ha.1 hb.1 ht,he _ ha.2.1 hb.2.1,he _ ha.2.2 hb.2.2⟩,
    hl.symm ▸ (mix h.cp (h.above hc hs hv) ht).le⟩

theorem continue_in (hp : p≤P) (hc : Binest.Circle (d.f p) 0 K) (ht : 0<tr (d.f P) 0)
    (hfin : (zeros (d.f P)).Finite) (hS : K⊆d.strip) : Tests.Present (field (d.f P)) 0 :=
  h.slide hp hc ht hfin (fun _ hx=>h.closed_disk hc hS hx)

end Chambers.Skies.Drift.Good