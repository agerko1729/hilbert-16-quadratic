import SkiesHavenFore261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
open Haven
theorem tilt_first (ho:p.σ=1) (ht:Weak w):
    (p.l*h.ratio₀)*Hopf.first p.raw.make p.center=Hopf.first w.f w.q:=by
  have hh:tr p.raw.make p.center=0:=((p.frame h.h).eigenvalues w.q).1.trans ht
  have hd:0<det p.raw.make p.center:=h.h.marked.2.1.2.trans_eq ((p.frame h.h).eigenvalues w.q).2.symm
  have hr:=clip_id hh hd h.Ypos.ne'
  have hw:=clip_id (b:=w.original) (m:=w.q) (by rw [h.h.orig_id];exact ht)
    (by rw [h.h.orig_id];exact h.h.marked.2.1.2) (center_level h.h).ne'
  obtain ⟨hu,hv,hl⟩:=h.focus_frame ho ht
  have he:=twist (k:=w.k) (p.nonzero h.h) h.ratio_pos.ne' hl
  have he₁:p.l-(2*w.k-1)*p.z=w.m:=by unfold l j;ring
  have he₂: -p.z*(p.l-w.k*p.z)=w.original.C:=by
    change _=w.f 5
    rw [area_eq h.h,←p.prod];unfold l;ring
  have he₃:2*w.k*(p.z/p.l)-w.k-1=p.raw.B:=by simp [raw,ho,tilt]
  rw [←hu,←hv,he₁,he₂,he₃] at he
  rw [h.h.orig_id,show w.original.q=w.k from h.h.k_id,show w.original.B=w.m from h.h.shear] at hw
  change p.l*clip p.raw.q _ p.raw.C _ _=_ at he
  rw [←hr,←hw,hv] at he
  have hn:0<Vx w.original w.q:=by
    unfold Vx;rw [h.h.orig_id];exact div_pos (Real.sqrt_pos.mpr h.h.marked.2.1.2) (center_level h.h)
  apply mul_left_cancel₀ (mul_pos (pow_pos hn 3) (sq_pos_of_pos h.ratio_pos)).ne'
  linear_combination he
end Chambers.Skies.Median.Pole.Shore