import SkiesMiddleOrder261
import AscendPositive261
import SctDampClean261

/-! The corrected coefficient of the other damping
chart has sign opposite to the physical shear. -/
open Set Function
noncomputable section
namespace Chambers.Skies.Median.Pole
open Chambers.Affine Chart Wheel Trine
variable {w : Data} (p : Pole w)
def c := Tests.chart p.raw
def center := p.map w.q
structure Usable : Prop where
  root : w.Roots
  hp : p.σ=1
  hd : (hi w).δ<0

namespace Usable
variable {p} (h : p.Usable)
include h
theorem rate : p.c.field.trace p.center=tr w.f w.q := by
  unfold c;rw [←Tests.spec,field_trace];exact ((p.frame h.root).eigenvalues _).1
theorem fix : p.c.field.eval p.center=0 := by
  unfold c;rw [←Tests.spec,field_eval];exact (frame_zeros (p.frame h.root) _).mpr h.root.zn.2.1
theorem base : 0<p.c.g := (p.ordered h.root h.hp h.hd).1
theorem pos : 0<p.c.q := p.tpos h.root
theorem small : p.c.q<1 := p.small h.root
theorem incline : p.c.B<0 := by
  have hi := p.signB h.root;rw [h.hp,one_mul] at hi;exact hi
theorem level : 0<p.center.2 := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := p.ordered h.root h.hp h.hd
  unfold center;rw [w.zenith];exact (h₁.trans h₂).trans h₃
theorem roots (he : p.c.HasOrbit p.center) : Nonempty p.c.BothRoots := by
  obtain ⟨G,hg,hs⟩ := he
  obtain ⟨z,hz,hz',⟨T,hT,hper⟩,e⟩ := hg
  let L : FourCycles.Loop p.c.field := ⟨z,hz,hz',T,hT,hper⟩
  have hl : ∀ t, 0 < (L.z t).2 := by
    rcases FourCycles.Perko.Chart.half_plane L with hl|hl
    · exact hl
    obtain ⟨s,hs⟩ := (FourCycles.Perko.Chart.frame.surrounds_level
      (show FourCycles.Surrounds (range L.z) p.center from e.symm ▸ hs)).2
    simp only [FourCycles.Perko.Chart.height] at hs
    exact ((hl s).not_gt (h.level.trans hs)).elim
  exact FourCycles.Perko.Chart.positive_pair L hl h.incline (mul_pos (by linarith only [h.pos]) h.base)
theorem reg (v : p.c.BothRoots) : v.params.regular :=
  ⟨(one_lt_div v.hr).mpr v.hrs,h.pos.ne',h.small.ne,by change p.c.q≠ -1;linarith only [h.pos],v.P_ne⟩
theorem time_pos (v : p.c.BothRoots) : 0< -p.c.B*v.r := mul_pos (neg_pos.mpr h.incline) v.hr
theorem score (v : p.c.BothRoots) : 0<v.params.L ↔ w.m<0 := by
  let q := p.c.q
  have hP : 0<1+2*q := by change 0<1+2*p.c.q;linarith only [h.pos]
  have hP' : 1+q*2≠0 := by linarith only [hP]
  have hb : p.c.B≠0 := h.incline.ne
  have he : v.params.L*(p.c.B^2*(1+2*q)^2)=((2*w.k-1)*q-1)*(w.k-q) := by
    change ((1-q)*(p.c.C/p.c.B^2)+q*(1+q)/(1+2*q)^2)*_=_
    field_simp
    dsimp [c,Tests.chart,raw,q];rw [h.hp];ring
  have hr := p.large h.root;rw [h.hp,one_mul] at hr
  have hg : ((2*w.k-1)*q-1)*p.l= -w.m := by
    change ((2*w.k-1)*p.tilt-1)*p.l=_
    rw [sub_mul,mul_assoc,p.t_eq h.root];unfold l j;ring
  have hd := sub_pos.mpr (h.small.trans h.root.k)
  have hs := mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_pos hP)
  rw [←mul_pos_iff_of_pos_right hs,he,mul_pos_iff_of_pos_right hd,
    ←mul_pos_iff_of_pos_right hr,hg,neg_pos]
theorem ceiling (ht : tr w.f w.q≠0) : Tests.Ceiling (field w.f) w.q := by
  apply Tests.Ceiling.unpush (p.frame h.root)
  exact Ascend.west_ceiling h.pos h.small h.incline h.base h.level
    (((p.frame h.root).eigenvalues _).1.trans_ne ht)
end Usable
end Chambers.Skies.Median.Pole