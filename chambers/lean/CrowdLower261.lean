import CrowdCorridor261

/-! A one-way secant of the saddle and the lone station
bounds the horizontal velocity on the old disk. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Binest (Circle Disk)
variable {w : Binest.Data} {p : Plane} {K : Set Plane}

def cut (w : Binest.Data) (p : Plane) := p.1+w.X*w.B*p.2+w.X-w.B
def otherCut (w : Binest.Data) (p : Plane) := p.1+w.A*w.Y*p.2+w.A-w.Y
def lambda (w : Binest.Data) := w.right-w.q*(w.X*w.B+w.A*w.Y)
def tilt (w : Binest.Data) : FourCycles.Frame := ⟨(w.X*w.B,-1),(1,0),by simp [FourCycles.wedge]⟩
theorem tilt_eq (w : Binest.Data) (p : Plane) : (tilt w).y p=p.1+w.X*w.B*p.2 := by
  simp [tilt,FourCycles.Frame.y,FourCycles.wedge];ring

theorem cut_split (w : Binest.Data) (p : Plane) : (vel (C w) p).1=
    lambda w*(vel (C w) p).2+w.q*cut w p*otherCut w p := by
  simp [C,w.form,Chart.rect,vel,hom,cut,otherCut,lambda,
    Binest.Data.C,Binest.Data.D,Binest.Data.E,Binest.Data.J];ring

namespace Roots
variable (h : Roots w)
include h
theorem cut_mark : 0<cut w w.a := by
  rw [show cut w w.a=(w.X-w.A)*(w.A+w.B)/w.A by
    unfold cut Binest.Data.a Chart.pt;dsimp only;field_simp [h.A.ne'];ring]
  exact div_pos (mul_pos (sub_pos.mpr h.ax) (add_pos h.A h.B)) h.A
theorem falling (hp : p∈J w) (he : cut w p=0) :
    (vel (C w) p).1+w.X*w.B*(vel (C w) p).2<0 := by
  have hx := mul_pos (sub_pos.mpr h.hi) (mul_pos h.X h.B)
  have hy := mul_neg_of_pos_of_neg (mul_pos h.lo h.A) h.Y
  have hl : 0<lambda w+w.X*w.B := by unfold lambda;linarith only [h.right,hx,hy]
  have hz : (vel (C w) p).2=(1-w.X*p.2)*(1+w.B*p.2) := by
    unfold cut at he
    simp [C,w.form,Chart.rect,vel,hom]
    linear_combination p.2*he
  rw [cut_split,he,mul_zero,zero_mul,add_zero,←add_mul,hz]
  exact mul_neg_of_pos_of_neg hl (mul_neg_of_neg_of_pos (sub_neg.mpr hp)
    (add_pos zero_lt_one (mul_pos h.B (h.high hp))))

theorem cut_orbit (hc : Circle (C w) w.a K) (hp : p∈K) : 0≤cut w p := by
  by_contra! hn
  obtain ⟨z,hz,hn',⟨T,hT,ht⟩,he⟩ := hc.orbit
  let L : FourCycles.Loop (field (C w)) := ⟨z,hz,hn',T,hT,ht⟩
  let g := fun t => cut w (z t)
  have hg (t : ℝ) : HasDerivAt g ((vel (C w) (z t)).1+w.X*w.B*(vel (C w) (z t)).2) t := by
    have h₁ := (tilt w).y_deriv L t
    simp only [tilt_eq,field_eval] at h₁
    exact (h₁.add_const w.X).sub_const w.B
  have hv (t : ℝ) (ht : g t=0) : deriv g t<0 := by
    rw [(hg t).deriv]
    exact h.falling (h.slab_disk hc (Binest.in_disk (he ▸ mem_range_self t))) ht
  obtain ⟨a,rfl⟩ := he.symm ▸ hp
  obtain ⟨b,hb⟩ := ((tilt w).surrounds_level (show FourCycles.Surrounds (range L.z) w.a from he.symm ▸ hc.around)).2
  rw [tilt_eq,tilt_eq] at hb
  have hpos : 0<g b := h.cut_mark.trans (sub_lt_sub_right (add_lt_add_left hb _) _)
  obtain ⟨t,ht,ht'⟩ := (FourCycles.level_crossings (f:=g)
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt) hT
    (fun t=>congrArg (cut w) (ht t)) ⟨a,hn⟩ ⟨b,hpos⟩
    (.inl (fun t he he' => ((hv t he).ne he').elim))).1
  exact (hv t ht).not_gt ht'

theorem cut_disk (hc : Circle (C w) w.a K) (hp : p∈Disk w.a K) : 0≤cut w p := by
  obtain ⟨v,hv,r,hr,rfl⟩ := hp
  have hh := add_nonneg (mul_nonneg hr.1 (h.cut_orbit hc hv)) (mul_nonneg (sub_nonneg.mpr hr.2) h.cut_mark.le)
  simp only [cut,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Prod.fst_sub,Prod.snd_sub] at *
  linarith only [hh]
end Roots
end Chambers.Fence.Crowd
