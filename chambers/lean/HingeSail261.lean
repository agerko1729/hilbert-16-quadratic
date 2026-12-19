import HingeOrder261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
open Wheel (Guard RegularRim inner rim)
open Wheel.Wash (peg circle recenter)
open FourCycles Confinement One.Stable
variable {K G:Set Plane}
open Ascend (hits)
open Rock (D Switch)
open Ascend.Basin.Vale (passes passage)
variable {l a b u:ℝ}
theorem landing (h:Axis f) (g':Axis g) (hw:Wheel.Turns f g)
    (hp:(field f).PeriodicOrbit G) (hs:Surrounds G 0) (ha:0<a) (hx:launch 0 a∈G):
    gap g 0 a<0 ∧ ∀r∈Ioc 0 a,HasRay (field g) 0 r:=by
  have hh:=h.bay g' hw hp hs
  have hk:=guard h.1 h.2.2 hp hs
  rw [horizon,circle_zero] at hk
  have he:peg a∈rim G:=edge_all hk hp (by simpa [launch,peg] using hx)
  refine ⟨hh.maximum ha he,fun r hr=>(hh.ray hr.1 ?_).1⟩
  rcases hr.2.eq_or_lt with rfl|hr'
  · exact Guard.rim_closure he
  exact subset_closure (Wheel.Wash.before ha he hr.1.le hr')
theorem Guide.axis (h:Guide f 0) (hz:vel f pole=0):Axis f:=⟨h.good,hz,h.sense⟩
theorem forward (hf:Guide f 0) (g':Axis g) (hz:vel f pole=0)
    (hw:Wheel.Turns f g) (hx:x∈hits (field f) 0):
    gap g 0 x<0 ∧ ∀r∈Ioc 0 x,HasRay (field g) 0 r:=by
  obtain ⟨G,h,hg,_⟩:=hf.radius hx
  exact landing (hf.axis hz) g' hw h (hf.room.surround h) hx.1.pos hg
theorem backward (hf:Guide f 0) (g':Axis g) (hz:vel f pole=0)
    (hw:Wheel.Turns g f) (hx:x∈hits (field f) 0):
    gap (back g) 0 x<0 ∧ ∀r∈Ioc 0 x,HasRay (field (back g)) 0 r:=by
  obtain ⟨G,h,hg,_⟩:=hf.radius hx
  obtain ⟨hp,hs⟩:=back_period h (hf.room.surround h)
  exact landing (hf.axis hz).mirror g'.mirror (mirror_turns hw) hp hs hx.1.pos ⟨_,hg,flip_launch _⟩
theorem Guide.falls (h:Guide f m) (hr:0<r) (hx:gap f m r<0)
    (hu:∀y∈Ioc 0 r,HasRay (field f) m y):∃a,Fall f m a r:=by
  obtain ⟨a,ha,hp⟩:=((show ∀ᶠa in 𝓝[>] (0:ℝ),a∈Ioo 0 r from Ioo_mem_nhdsGT hr).and
    ((source_sign h.good ((field_trace ..).trans_gt h.hs.2.1)).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,ha.2,fun _ hy=>hu _ ⟨ha.1.trans_le hy.1,hy.2⟩,hp (hu a ⟨ha.1,ha.2.le⟩),hx⟩
theorem tail_down (hf:Guide f 0) (hg:Guide g 0) (ha:vel f pole=0) (hb:vel g pole=0)
    (hw:Wheel.Turns g f) (hy:y∈hits (field g) 0):Down f 0:=by
  obtain ⟨hs,hu⟩:=forward hg (hf.axis ha) hb hw hy
  obtain ⟨a,h⟩:=hf.falls hy.1.pos hs hu
  exact ⟨_,_,h⟩
theorem Wave.earlier (h:Guide f m) (w:Wave f m a b r) (hy:y∈Ioo b r)
    (hy':y∈hits (field f) m) (hx:gap f m x<0) (hu:∀s∈Ioc 0 x,HasRay (field f) m s):x<y:=by
  obtain ⟨t,ht,ht'⟩:=w.fall.root h.room.zero
  have no (s:ℝ) (hs:y<s) (he:s∈hits (field f) m):False:=by
    rcases Rock.Marina.Two.total h.limit ht' hy' he (ht.2.trans hy.1).ne with he|he
    · exact ((ht.2.trans hy.1).trans hs).ne' he
    exact hs.ne' he
  by_contra! hn
  have hl:y<x:=hn.lt_of_ne (by rintro rfl;exact hx.ne hy'.2)
  rcases lt_trichotomy x r with hv|rfl|hv
  · obtain ⟨u,hu,hj⟩:=(w.ray.mono (hy.1.trans hl).le le_rfl).root h.room.zero hv (mul_neg_of_neg_of_pos hx w.top)
    exact no _ (hl.trans hu.1) hj
  · exact hx.not_ge w.top.le
  have hh:Rays f m r x:=fun _ hh=>hu _ ⟨(hy'.1.pos.trans hy.2).trans_le hh.1,hh.2⟩
  obtain ⟨u,hu,hj⟩:=hh.root h.room.zero hv (mul_neg_of_pos_of_neg w.top hx)
  exact no _ (hy.2.trans hu.1) hj

end Chambers.Hinge
